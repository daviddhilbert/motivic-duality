#!/usr/bin/env python3
"""Check or regenerate the blueprint of Motivic duality and punctured neighborhoods.

The check compares the registry with the list of numbered statements in `inventory.json`, checks its
dependency graph and its typesetting, verifies the declaring files and lines and the transitive
imports of the root module, and checks the generated files, source revision and package inputs. With
--rendered, also verify the source links and dependency graph of the generated website.
"""
from collections import Counter
from pathlib import Path
import argparse
import hashlib
import html
import json
import re
import subprocess
import sys
import xml.etree.ElementTree as ET
from urllib.parse import unquote, urlsplit

# The macOS system Python can redirect bytecode caches outside the checkout.
sys.dont_write_bytecode = True
import lean_anchors

ROOT = lean_anchors.ROOT
BP = ROOT / 'blueprint'
NODES = BP / 'nodes.json'
SECTIONS = BP / 'sections.json'
INVENTORY = BP / 'inventory.json'
CONTENT = BP / 'src/content.tex'
COMMON = BP / 'src/common.tex'
LINKS = BP / 'src/source-links.tsv'
COUNTS = BP / 'src/counts.tex'
RECEIPT = BP / 'proof-source-manifest.json'
STATUSES = ('formalized', 'partial', 'assumed', 'not formalized')
# The kinds of the numbered statements, and those of the items without a statement number.
STATEMENT_KINDS = ('theorem', 'proposition', 'lemma', 'corollary', 'remark')
KINDS = (*STATEMENT_KINDS, 'definition', 'example', 'formula', 'hypothesis')
FIELDS = ('title', 'statement', 'proof', 'scope_note')
# The Lean name of the one hypothesis from the literature.
HYPOTHESIS = 'EquivariantCompactification'
PACKAGE_INPUTS = [
    'lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'MotivicDuality.lean',
    *(f'section {n}/MotivicDualitySection{n}.lean' for n in lean_anchors.SECTIONS),
]
FINGERPRINTED = [*PACKAGE_INPUTS, *(f'section {n}/README.md' for n in lean_anchors.SECTIONS)]
LEAN_SOURCES = [*PACKAGE_INPUTS, *(f':(glob)section {n}/**/*.lean' for n in lean_anchors.SECTIONS)]
# An inline formula that is wider than this takes more than about a third of a line.
INLINE_LIMIT = 21.5
STANDARD = set('''
    begin end item emph textbf texttt textit text ref tag href par quad qquad
    mathbb mathcal mathrm mathscr mathfrak mathbf operatorname widetilde widehat bar tilde hat overline
    left right bigl bigr Bigl Bigr biggl biggr middle frac tfrac dfrac binom sqrt
    sum prod int coprod bigsqcup bigcup bigcap sum limits substack
    alpha beta gamma delta epsilon varepsilon zeta eta theta kappa lambda mu nu xi pi rho sigma tau
    phi varphi chi psi omega Gamma Delta Theta Lambda Xi Pi Sigma Phi Psi Omega ell partial
    in notin ni subset subseteq supset supseteq setminus cup cap sqcup emptyset infty varnothing
    to longrightarrow rightarrow longmapsto mapsto hookrightarrow twoheadrightarrow xrightarrow leftarrow
    Longrightarrow Longleftrightarrow Rightarrow iff implies cong simeq sim equiv approx ne neq le leq ge geq
    times otimes boxtimes oplus cdot cdots ldots dots vdots ddots circ bullet ast star wedge vee
    mid lvert rvert lVert rVert langle rangle lfloor rfloor lceil rceil dim deg det ker min max sup inf log
    exp gcd lim sharp diamond hline bmod pmod colon forall exists neg prime dagger pm mp prec succ
'''.split())


def load(path):
    return json.loads(path.read_text(encoding='utf-8'))


def dump(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')


def heading(node):
    """The number of an item as it is printed, such as `Theorem 1.1` or `Formula (8.4)`."""
    return node['number']


def printed(node):
    return node['number'].split(' ', 1)[1]


def environment(node):
    number = printed(node)
    kind = node['kind']
    title = node.get('title') or ''
    if '[' in title or ']' in title:
        title = '{' + title + '}'
    plain = re.fullmatch(r'\d+\.(\d+)', number)
    if plain:
        lines = [rf'\setcounter{{theorem}}{{{int(plain[1]) - 1}}}']
    else:
        lines = [rf'\renewcommand{{\thetheorem}}{{{number}}}']
    lines += [rf'\begin{{{kind}}}[{title}]', rf'\label{{{node["id"]}}}']
    names = [declaration['name'] for declaration in node['declarations']]
    if names:
        lines.append(r'\lean{' + ', '.join(names) + '}')
        # Only a complete item gets a check mark.
        if node['lean_status'] == 'formalized':
            lines.append(r'\leanok')
    if node['uses']:
        lines.append(r'\uses{' + ', '.join(node['uses']) + '}')
    lines.append(node['statement'])
    if node.get('scope_note'):
        note = {
            'formalized': 'Formalization',
            'partial': 'Partially formalized',
            'assumed': 'Assumed, not proved',
            'not formalized': 'Not formalized',
        }[node['lean_status']]
        lines.extend(['', rf'\emph{{{note}.}} ' + node['scope_note']])
    lines.append(rf'\end{{{kind}}}')
    if not plain:
        lines.append(r'\renewcommand{\thetheorem}{\thesection.\arabic{theorem}}')
    if node.get('proof'):
        lines.extend(['', r'\begin{proof}'])
        if node['proof_uses']:
            lines.append(r'\uses{' + ', '.join(node['proof_uses']) + '}')
        if node['lean_status'] == 'formalized':
            lines.append(r'\leanok')
        lines.extend([node['proof'], r'\end{proof}'])
    return '\n'.join(lines)


def generate_content(nodes, sections):
    parts = ['% Generated by blueprint/scripts/check.py --write from nodes.json and sections.json.',
             '% Edit those files to update the blueprint.']
    for section in sections:
        parts.extend(['', rf'\section{{{section["title"]}}}', rf'\label{{{section["label"]}}}',
                      section['intro']])
        parts.extend('\n' + environment(node) for node in nodes if node['section'] == section['number'])
    return '\n'.join(parts) + '\n'


def generate_counts(nodes, declarations):
    """The sentences with the numbers of items and declarations on the start page."""
    count = Counter(node['lean_status'] for node in nodes)
    by_status = ', '.join(f'{count[status]} {status}' for status in STATUSES if count[status])
    return ('% Generated by blueprint/scripts/check.py --write from nodes.json.\n'
            f'The site has {len(nodes)} items, with links to {declarations} Lean declarations. '
            f'The items by status: {by_status}.\n')


def check_inventory(nodes, sections, errors):
    """Compare section titles and statement numbers with the recorded list of the paper."""
    inventory = load(INVENTORY)
    if [s['title'] for s in sections] != inventory['sections']:
        errors.append('section titles differ from inventory.json')
    if [s['number'] for s in sections] != list(range(1, len(inventory['sections']) + 1)):
        errors.append('section numbers differ from inventory.json')
    actual = [heading(node) for node in nodes if node['kind'] in STATEMENT_KINDS
              and re.fullmatch(r'\d+\.\d+', printed(node))]
    if actual != inventory['statements']:
        missing = Counter(inventory['statements']) - Counter(actual)
        extra = Counter(actual) - Counter(inventory['statements'])
        errors.append(f'numbered statements differ from inventory.json: missing {list(missing)}, '
                      f'extra {list(extra)}, or in another order')
    last = {int(n): count for n, count in inventory['formulas'].items()}
    for node in nodes:
        for field in FIELDS:
            for section, number in re.findall(r'\((\d)\.(\d+)\)', node.get(field) or ''):
                if not 1 <= int(number) <= last.get(int(section), 0):
                    errors.append(f'node {node["id"]}: {field} names the unknown formula ({section}.{number})')


def check_paper(errors):
    """If a copy of the paper is present, compare inventory.json with it."""
    paper = ROOT / 'paper/motivic-duality.tex'
    if not paper.is_file():
        return False
    inventory = load(INVENTORY)
    text = re.sub(r'(?<!\\)%[^\n]*', '', paper.read_text(encoding='utf-8'))
    text = text.split(r'\begin{document}', 1)[1]
    sections, statements, count = [], [], 0
    for match in re.finditer(r'\\section\{([^}]+)\}|\\begin\{(' + '|'.join(STATEMENT_KINDS) + r')\}', text):
        if match[1]:
            sections.append(match[1])
            count = 0
        else:
            count += 1
            statements.append(f'{match[2].capitalize()} {len(sections)}.{count}')
    if sections != inventory['sections']:
        errors.append('inventory.json: section titles differ from the paper')
    if statements != inventory['statements']:
        errors.append('inventory.json: numbered statements differ from the paper')
    return True


def without_displays(text):
    return re.sub(r'(?<!\\)\\\[.*?(?<!\\)\\\]|\\begin\{(align\*?|equation\*?)\}.*?\\end\{\1\}', ' ', text, flags=re.S)


def formulas(text):
    """Yield the inline formulas of a text."""
    yield from re.findall(r'(?<!\\)\$([^$]+)\$', without_displays(text))


def prose(text):
    """The text outside the formulas."""
    return re.sub(r'(?<!\\)\$[^$]+\$', ' ', without_displays(text))


def width(formula):
    """A rough width of a formula, in units of one letter; relations count twice and scripts less."""
    formula = re.sub(r'\\(?:mathrm|operatorname|mathcal|mathbb|mathscr|mathfrak|mathbf|text|bar|widetilde|widehat|bigl|bigr'
                     r'|left|right)\b|\\[,;!]', '', formula)
    formula = re.sub(r'\\(?:val|res|Var|Vol|Spec)\b', 'xxx', formula)
    formula = re.sub(r'\\(?:rv|Tw|RV|VF|vrv|to|in|notin|le|leq|ge|geq|ne|neq|subset|subseteq|simeq|mapsto|hookrightarrow'
                     r'|longrightarrow|setminus|times|otimes|boxtimes)\b|[=<>:]', 'xx', formula)
    formula = re.sub(r'\\([{}])', '|', re.sub(r'\\[A-Za-z]+', 'x', formula))
    scripts = re.findall(r'[_^](?:\{([^{}]*)\}|(\S))', formula)
    line = re.sub(r'[_^](?:\{[^{}]*\}|\S)', '', formula)

    def size(text):
        return len(re.sub(r'[\s{}\\]', '', text))
    return size(line) + 0.7 * sum(size(group or symbol) for group, symbol in scripts)


def check_text(where, field, text, by_id, macros, errors):
    braces = re.sub(r'\\[{}]', '', text)
    if braces.count('{') != braces.count('}'):
        errors.append(f'{where}: unbalanced braces in {field}')
    if len(re.findall(r'(?<!\\)\$', text)) % 2:
        errors.append(f'{where}: unbalanced dollar signs in {field}')
    if Counter(re.findall(r'\\begin\{([^}]+)\}', text)) != Counter(re.findall(r'\\end\{([^}]+)\}', text)) \
            or len(re.findall(r'(?<!\\)\\\[', text)) != len(re.findall(r'(?<!\\)\\\]', text)):
        errors.append(f'{where}: unbalanced environments in {field}')
    if re.search(r'\\(?:eqref|cite|label|refstepcounter|newcommand|def)\b|(?<!\\)%', text):
        errors.append(f'{where}: {field} uses a citation, a label, an equation reference, a definition or a comment')
    if re.search(r'\\\\\s*\[(?!-?[\d.]+\s*(?:pt|em|ex|mm)\])', text):
        errors.append(f'{where}: {field} has a bracket after a line break; write {{}}[')
    if re.search(r'(?<!\\)[_^&#]', prose(text)):
        errors.append(f'{where}: {field} uses _, ^, & or # outside a formula')
    if '\u2014' in text or '---' in text:
        errors.append(f'{where}: {field} uses a dash')
    for target in re.findall(r'\\ref\{([^}]+)\}', text):
        if target not in by_id:
            errors.append(f'{where}: {field} refers to the unknown item {target}')
    for command in set(re.findall(r'\\([A-Za-z]+)', text)):
        if command not in macros and command not in STANDARD:
            errors.append(f'{where}: {field} uses the undefined command \\{command}')
    for formula in formulas(text):
        if width(formula) > INLINE_LIMIT:
            errors.append(f'{where}: {field} has a long inline formula (display it): ${formula}$')


def check_registry(nodes, sections, errors):
    by_id = {node['id']: node for node in nodes}
    if len(by_id) != len(nodes):
        errors.append('duplicate node ids')
    if len({heading(node) for node in nodes}) != len(nodes):
        errors.append('duplicate item numbers')
    macros = set(re.findall(r'\\newcommand\{\\([A-Za-z]+)\}', COMMON.read_text(encoding='utf-8')))
    everything = ''
    for node in nodes:
        where = f'node {node["id"]}'
        if not re.fullmatch(r'[A-Za-z0-9-]+', node['id']):
            errors.append(f'{where}: id must use letters, digits and hyphens')
        if node['kind'] not in KINDS or node['number'].split(' ')[0].lower() != node['kind']:
            errors.append(f'{where}: kind {node["kind"]} does not match {node["number"]}')
        number = re.fullmatch(r'\(?(\d)\.(?:\d+′?|[A-Z])\)?', printed(node))
        if not number or int(number[1]) != node['section']:
            errors.append(f'{where}: {node["number"]} does not match section {node["section"]}')
        if node['lean_status'] not in STATUSES:
            errors.append(f'{where}: unknown status {node["lean_status"]}')
        if (node['lean_status'] == 'not formalized') != (not node['declarations']):
            errors.append(f'{where}: declarations must be empty exactly when not formalized')
        if node['lean_status'] != 'formalized' and not node.get('scope_note'):
            errors.append(f'{where}: a {node["lean_status"]} node needs a scope note')
        if node['proof_uses'] and not node.get('proof'):
            errors.append(f'{where}: proof dependencies need a proof outline')
        if not node.get('proof') and node['kind'] not in ('definition', 'hypothesis') \
                and node['lean_status'] != 'not formalized':
            errors.append(f'{where}: a result needs a proof outline')
        if not node['title'].strip() or not node['statement'].strip():
            errors.append(f'{where}: empty title or statement')
        dependencies = node['uses'] + node['proof_uses']
        if len(set(dependencies)) != len(dependencies):
            errors.append(f'{where}: a dependency is listed twice')
        for dep in dependencies:
            if dep not in by_id:
                errors.append(f'{where}: unknown dependency {dep}')
        for field in FIELDS:
            text = node.get(field) or ''
            everything += text
            check_text(where, field, text, by_id, macros, errors)
    for section in sections:
        everything += section['intro'] + section['title']
        check_text(f'section {section["number"]}', 'intro', section['intro'], by_id, macros, errors)
    for macro in macros:
        if not re.search(r'\\' + macro + r'(?![A-Za-z])', everything):
            errors.append(f'src/common.tex defines the unused macro \\{macro}')

    visiting, visited = [], set()

    def visit(node_id):
        if node_id in visiting:
            path = visiting[visiting.index(node_id):] + [node_id]
            errors.append('cyclic dependencies: ' + ' -> '.join(path))
            return
        if node_id in visited or node_id not in by_id:
            return
        visiting.append(node_id)
        node = by_id[node_id]
        for dep in node['uses'] + node['proof_uses']:
            visit(dep)
        visiting.pop()
        visited.add(node_id)

    for node_id in by_id:
        visit(node_id)

    linked = {dep for node in nodes for dep in node['uses'] + node['proof_uses']}
    for node in nodes:
        if not node['uses'] and not node['proof_uses'] and node['id'] not in linked:
            errors.append(f'node {node["id"]}: isolated in the dependency graph')


def check_hypothesis(nodes, errors):
    """An item depends on the assumed item exactly when its scope note says so."""
    by_id = {node['id']: node for node in nodes}
    found = {}

    def depends(node_id):
        if node_id not in found:
            node = by_id[node_id]
            found[node_id] = node['lean_status'] == 'assumed' or any(
                [depends(dep) for dep in node['uses'] + node['proof_uses']])
        return found[node_id]

    for node in nodes:
        note = node.get('scope_note') or ''
        named = HYPOTHESIS in note
        if depends(node['id']) and not named:
            errors.append(f'node {node["id"]}: depends on the hypothesis, but the scope note does not name it')
        # A scope note may name the hypothesis to say that a part of the item does not use it, or
        # that a further declaration does. Then it must say that the statement uses no hypothesis.
        if named and not depends(node['id']) and 'no hypothesis' not in note:
            errors.append(f'node {node["id"]}: the scope note names the hypothesis, but no dependency leads to it')
    return {node_id for node_id in by_id if depends(node_id)}


def check_linked_revision(revision, errors):
    if not re.fullmatch(r'[0-9a-f]{40}|[0-9a-f]{64}', revision):
        errors.append('the linked revision must be a full Git commit hash')
        return
    git = ['git', '--no-optional-locks', '-C', str(ROOT)]
    available = subprocess.run(git + ['cat-file', '-t', revision], capture_output=True, text=True)
    if available.stdout.strip() != 'commit':
        errors.append(f'linked revision {revision} is not available in this checkout')
        return
    diff = subprocess.run(git + ['diff', '--no-ext-diff', '--quiet', revision, '--', *LEAN_SOURCES])
    if diff.returncode:
        errors.append(f'Lean sources or package inputs differ from the linked revision {revision}')


def check_rendered(nodes, registry, errors):
    web = BP / 'web'
    pages = list(web.glob('*.html'))
    graph = web / 'dependency-graph.svg'
    if not (web / 'index.html').is_file() or not graph.is_file():
        errors.append('missing rendered site or dependency graph')
        return
    contents = {page.name: page.read_text(encoding='utf-8') for page in pages}
    text = html.unescape('\n'.join(contents.values()))
    for name, target in registry.items():
        if target not in text:
            errors.append(f'missing rendered Lean link: {name}')
    if '??' in re.sub(r'<script.*?</script>', '', text, flags=re.S):
        errors.append('the rendered site has an unresolved reference')
    anchors = {name: set(re.findall(r'\b(?:id|name)=["\']([^"\']+)["\']', page)) for name, page in contents.items()}
    for name, page in contents.items():
        for href in re.findall(r'<a\b[^>]*\bhref=["\']([^"\']*)["\']', page):
            link = urlsplit(html.unescape(href))
            if link.scheme or not (link.path or link.fragment):
                continue
            target = unquote(link.path) or name
            if not (web / target).is_file():
                errors.append(f'{name}: broken link {href}')
            elif link.fragment and target in anchors and unquote(link.fragment) not in anchors[target]:
                errors.append(f'{name}: link to a missing place {href}')
    svg = ET.parse(graph).getroot()
    graph_nodes = [g for g in svg.iter() if g.tag.endswith('}g') and g.attrib.get('class') == 'node']
    if len(graph_nodes) != len(nodes):
        errors.append(f'expected {len(nodes)} graph nodes, found {len(graph_nodes)}')
    for group in graph_nodes:
        links = [anchor for anchor in group.iter() if anchor.tag.endswith('}a')]
        if not links:
            errors.append('unlinked graph node')
        for anchor in links:
            href = anchor.attrib.get('{http://www.w3.org/1999/xlink}href', anchor.attrib.get('href', ''))
            link = urlsplit(href)
            if link.scheme or not link.fragment or unquote(link.fragment) not in anchors.get(unquote(link.path), ()):
                errors.append(f'graph link without a statement: {href}')


def same_file(path, expected, errors, regenerate):
    if not path.is_file() or path.read_text(encoding='utf-8') != expected:
        errors.append(f'{path.relative_to(BP)} differs from its inputs; run {regenerate}')


def failed(errors):
    print('\n'.join(errors), file=sys.stderr)
    return 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='refresh anchors and generated files')
    parser.add_argument('--revision', help='with --write: commit targeted by this repository’s source links')
    parser.add_argument('--rendered', action='store_true', help='also verify blueprint/web')
    args = parser.parse_args()
    if args.revision and not args.write:
        parser.error('--revision requires --write')

    nodes, sections = load(NODES), load(SECTIONS)
    receipt = load(RECEIPT) if RECEIPT.is_file() else {}
    revision = args.revision or receipt.get('proof_revision')
    if not revision:
        parser.error('supply --write --revision REV to initialize the proof-source manifest')
    errors = []
    check_inventory(nodes, sections, errors)
    compared = check_paper(errors)
    check_registry(nodes, sections, errors)
    if errors:
        return failed(errors)
    conditional = check_hypothesis(nodes, errors)
    check_linked_revision(revision, errors)
    web = (BP / 'src/web.tex').read_text(encoding='utf-8')
    thms = re.search(r'thms=([a-z+]+)', web)
    if not thms or set(thms[1].split('+')) != set(KINDS):
        errors.append('src/web.tex does not list the kinds of the items')
    if errors:
        return failed(errors)

    index, imported = lean_anchors.index()
    committed = lean_anchors.linked_paths(revision)
    registry = {}
    for node in nodes:
        names = set()
        for position, declaration in enumerate(node['declarations']):
            name, where = declaration['name'], f'node {node["id"]}'
            if name in names:
                errors.append(f'{where}: duplicate declaration {name}')
            names.add(name)
            if name not in index:
                errors.append(f'{where}: no declaration {name} in this repository')
                continue
            file, line = lean_anchors.resolve(index[name], imported)
            if args.write:
                declaration.update(file=file, line=line)
            saved = (declaration.get('file'), declaration.get('line'))
            if saved != (file, line):
                errors.append(f'{where}: {name} is declared at {file}:{line}')
            elif not lean_anchors.line_matches(file, line, name):
                errors.append(f'{where}: line {file}:{line} does not declare {name}')
            if file not in imported:
                errors.append(f'{where}: {name} is in {file}, which the root module does not import')
            if file not in committed:
                errors.append(f'{where}: {name} is in {file}, which is absent at the linked revision')
            if position == 0 and node['id'] not in conditional \
                    and HYPOTHESIS in lean_anchors.signature(file, line):
                errors.append(f'{where}: {name} takes {HYPOTHESIS}, but no dependency leads to it')
            registry[name] = lean_anchors.url(file, line, revision)
    if errors:
        return failed(errors)

    content = generate_content(nodes, sections)
    counts = generate_counts(nodes, len(registry))
    links = ''.join(f'{name}\t{target}\n' for name, target in registry.items())
    fingerprints = {file: hashlib.sha256((ROOT / file).read_bytes()).hexdigest() for file in FINGERPRINTED}
    recorded = {'proof_revision': revision, 'sha256': fingerprints}
    if args.write:
        dump(NODES, nodes)
        CONTENT.write_text(content, encoding='utf-8')
        LINKS.write_text(links, encoding='utf-8')
        COUNTS.write_text(counts, encoding='utf-8')
        dump(RECEIPT, recorded)
    else:
        same_file(CONTENT, content, errors, 'check.py --write')
        same_file(LINKS, links, errors, 'check.py --write')
        same_file(COUNTS, counts, errors, 'check.py --write')
        if set(receipt.get('sha256', {})) != set(fingerprints):
            errors.append('the proof-source manifest does not list exactly the fingerprinted inputs')
        for file, expected in fingerprints.items():
            if receipt.get('sha256', {}).get(file) != expected:
                errors.append(f'input changed since the blueprint was checked: {file}')

    if args.rendered:
        check_rendered(nodes, registry, errors)
    if errors:
        return failed(errors)
    print(json.dumps({'status': 'PASS', 'nodes': len(nodes),
                      'by_section': {s['number']: sum(n['section'] == s['number'] for n in nodes) for s in sections},
                      'by_status': {s: sum(n['lean_status'] == s for n in nodes) for s in STATUSES},
                      'using_the_hypothesis': len(conditional) - sum(n['lean_status'] == 'assumed' for n in nodes),
                      'declarations': len(registry), 'linked_revision': revision,
                      'compared_with_the_paper': compared, 'rendered': args.rendered}))
    return 0


if __name__ == '__main__':
    sys.exit(main())
