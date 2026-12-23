#!/usr/bin/env python3
"""Index the declarations and imports of the libraries MotivicDualitySection2 to MotivicDualitySection8."""
from pathlib import Path
from urllib.parse import quote
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
REPOSITORY = 'https://github.com/daviddhilbert/motivic-duality'
SECTIONS = range(2, 9)
ROOT_MODULE = 'MotivicDuality'
KEYWORDS = 'theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom|alias'
DECL = re.compile(
    r'^(?:@\[[^\]]*\]\s*)*'
    r'(?:(?:public|private|protected|noncomputable|partial|unsafe|nonrec|meta)\s+)*'
    r'(' + KEYWORDS + r')\s+'
    r'(?!:)([\w.\u2070-\u209f\u0300-\u036f\u1d2c-\u1dbf\'!?]+|«[^»]+»)')
NAMESPACE = re.compile(r'^namespace\s+(\S+)')
SECTION = re.compile(r'^(?:(?:public|noncomputable|meta)\s+)*section(?:\s+(\S+))?\s*$')
END = re.compile(r'^end(?:\s+(\S+))?\s*$')
IMPORT = re.compile(r'^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(.+)$')
COMMENT_OR_STRING = re.compile(r'/\-|-\/|--|"(?:[^"\\]|\\.)*"')


def strip_comments(lines):
    """Yield pairs of 1-based line numbers and source, preserving string literals."""
    depth = 0
    for number, line in enumerate(lines, 1):
        parts = []
        i = 0
        while i < len(line):
            if depth:
                marker = re.search(r'/\-|-\/', line[i:])
                if marker is None:
                    break
                depth += 1 if marker[0] == '/-' else -1
                i += marker.end()
            else:
                marker = COMMENT_OR_STRING.search(line, i)
                if marker is None:
                    parts.append(line[i:])
                    break
                parts.append(line[i:marker.start()])
                i = marker.end()
                if marker[0] == '--':
                    break
                if marker[0] == '/-':
                    depth += 1
                else:
                    parts.append(marker[0])
        yield number, ''.join(parts)


def scan(path):
    """Return declared names with source lines, and imported module names."""
    stack, found, imports = [], {}, []
    for number, text in strip_comments(path.read_text(encoding='utf-8-sig').splitlines()):
        text = text.strip()
        if match := NAMESPACE.match(text):
            stack.append(match[1].split('.'))
        elif SECTION.match(text):
            stack.append([])
        elif END.match(text) and stack:
            stack.pop()
        elif match := IMPORT.match(text):
            imports.extend(match[1].split())
        elif match := DECL.match(text):
            name = match[2]
            parts = name.split('.')[1:] if name.startswith('_root_.') else [
                *[component for namespace in stack for component in namespace], name
            ]
            qualified = '.'.join(part.removeprefix('«').removesuffix('»') for part in parts)
            found.setdefault(qualified, number)
    return found, imports


def linked_paths(revision):
    """Files of the section folders that are present at the linked commit."""
    return set(subprocess.check_output(
        ['git', '-C', str(ROOT), 'ls-tree', '-r', '--name-only', '-z', revision, '--',
         *(f'section {n}' for n in SECTIONS)],
        text=True,
    ).rstrip('\0').split('\0'))


def module_paths():
    """Yield (module, file relative to the repository)."""
    yield ROOT_MODULE, f'{ROOT_MODULE}.lean'
    for n in SECTIONS:
        folder = ROOT / f'section {n}'
        library = f'MotivicDualitySection{n}'
        for path in [folder / f'{library}.lean', *sorted((folder / library).rglob('*.lean'))]:
            module = '.'.join(path.relative_to(folder).with_suffix('').parts)
            yield module, path.relative_to(ROOT).as_posix()


def index():
    """Return the declaration locations and the files in the transitive root-import closure."""
    found, imports, locations = {}, {}, {}
    for module, file in module_paths():
        declarations, imports[module] = scan(ROOT / file)
        locations[module] = file
        for name, line in declarations.items():
            found.setdefault(name, []).append((file, line))

    reachable, pending = set(), [ROOT_MODULE]
    while pending:
        module = pending.pop()
        if module in reachable or module not in imports:
            continue
        reachable.add(module)
        pending.extend(imports[module])
    return found, {locations[module] for module in reachable}


def resolve(locations, imported):
    """Prefer a defining module in the root-import closure."""
    return min(locations, key=lambda loc: (loc[0] not in imported, *loc))


def line_matches(file, line, name):
    text = (ROOT / file).read_text(encoding='utf-8-sig').splitlines()[line - 1]
    short = re.escape(name.rsplit('.', 1)[-1])
    return re.search(r'\b(?:' + KEYWORDS + r')\s+(?:\S*\.)?«?'
                     + short + r'»?(?![\w.\'!?])', text) is not None


def url(file, line, revision):
    return f'{REPOSITORY}/blob/{revision}/{quote(file)}#L{line}'


def signature(file, line):
    """The text of a declaration from its first line to the first `:=`, `where` or bar."""
    lines = (ROOT / file).read_text(encoding='utf-8-sig').splitlines()[line - 1:]
    text = '\n'.join(lines[:60])
    end = re.search(r':=(?!\s*by\s+(?:exact|infer)[^\n]*\))|\bwhere\b|^\s*\|', text, re.M)
    return text[:end.start()] if end else text
