# Blueprint

This blueprint follows the paper *Motivic duality and punctured neighborhoods*. It has a statement
and a short proof outline for every numbered statement of the paper, for its main displayed formulas,
and for the definitions and unnumbered results that they use. The text of the paper is not in this
repository; the statements and outlines were written for this site.

Each node links first to the Lean statement in the form of the paper, in
`section <N>/MotivicDualitySection<N>/PaperStatements.lean` (for formulas (2.1) to (2.8), in
`Background.lean` of Section 2), and then to further declarations.

The number of a node is

- the number of the paper for a theorem, proposition, lemma, corollary or remark (`Theorem 1.1`);
- the number of the displayed formula in parentheses (`Formula (8.4)`, `Definition (5.5)`);
- a letter for an item without a number in the paper (`Definition 2.A`).

The Lean status of a node is

- `formalized` when Lean proves the statement of the node. The scope note says how this statement
  differs from the displayed form in the paper, if it does, and which hypothesis it uses;
- `partial` when a part of the statement is missing in Lean;
- `assumed` when Lean states the result and takes it as a hypothesis. This is the case for
  Hypothesis 3.A, `EquivariantCompactification`, the existence of smooth equivariant
  compactifications;
- `not formalized` when nothing is stated in Lean. This is the case for Remark 7.6, an analogy.

The start page of the site gives the number of items with each status and the number of linked
declarations. A check mark on the site means that the status is `formalized`. In the dependency graph, the results
that use Hypothesis 3.A have a lighter color. Their scope notes name it.

## Files

- `nodes.json` records the numbering, statements, proof outlines, dependencies, Lean status, scope
  notes and source anchors.
- `sections.json` contains the section titles and introductions.
- `inventory.json` lists the section titles, the numbered statements and the formula numbers of the
  paper.
- `src/common.tex` contains the theorem environments and the macros. `src/content.tex`,
  `src/counts.tex` and `src/source-links.tsv` are generated from the registry and the section
  introductions.
- `src/web_output.py`, `src/web_output.css` and `src/templates/` adjust the HTML output: labels of
  lists, the spacing of inequalities, and punctuation after a formula.
- `proof-source-manifest.json` records the commit used for the source links, and fingerprints of
  the package inputs and of the section READMEs.

## Build and check

Run the commands from the repository root. The source check needs only Python 3 and a Git checkout
that contains the linked commit.

```sh
python3 blueprint/scripts/check.py
```

It checks that

- every numbered statement of `inventory.json` has a node, in the same order;
- the dependency graph has no cycle and no isolated node;
- a node has a dependency path to Hypothesis 3.A exactly when its scope note says that it uses it,
  and the main Lean declaration of the other nodes does not take it;
- every command in the text is defined, and no long formula is inline;
- each linked declaration is at the recorded file and line, in a module that `MotivicDuality`
  imports;
- the local Lean sources are those of the linked commit, and the generated files and the input
  fingerprints are current.

If a copy of the paper is at `paper/motivic-duality.tex`, the script also compares `inventory.json` with it.

After editing the registry or the section introductions, regenerate the TeX and the links and refresh
the anchors and fingerprints.

```sh
python3 blueprint/scripts/check.py --write
python3 blueprint/scripts/check.py
```

Use `--write --revision <commit>` to move the source links to a commit whose Lean sources and
package inputs match the checkout.

To render locally, install Graphviz with its development headers and the Python dependencies, then
build and check the site.

```sh
python3 -m pip install -r blueprint/requirements.txt
mkdir -p blueprint/web
(cd blueprint/src && plastex -c plastex.cfg web.tex)
python3 blueprint/scripts/check.py --rendered
```

Open `blueprint/web/index.html` to browse the statements and the dependency graph. The formulas are
set by MathJax, which the browser loads from the network. `blueprint/src/print.tex` is the print
version. The [workflow](../.github/workflows/blueprint.yml) runs the source and rendered checks on
pushes to `main` that touch the inputs, and publishes the site through GitHub Pages.

## Attribution

The scaffold adapts the blueprints of
[motivic-integration-and-milnor](https://github.com/daviddhilbert/motivic-integration-and-milnor/tree/main/blueprint)
and [Fourier-ACVF](https://github.com/daviddhilbert/Fourier-ACVF/tree/main/blueprint), which credit
diamond-integral, Fubini-theorems, ACVF-QE and special-transformations. The clickable graph helper
in `src/dependency_graph.py` retains its MIT notice. The renderer is Patrick Massot's
`leanblueprint` 0.0.20.
