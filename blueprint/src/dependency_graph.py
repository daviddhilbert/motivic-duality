# Adapted from daviddhilbert/special-transformations (MIT), via the ACVF-QE, Fubini-theorems,
# diamond-integral, Fourier-ACVF and motivic-integration-and-milnor blueprints; see
# blueprint/README.md.
"""Render a clickable dependency graph for local file previews.

The colors show the Lean status of an item, and whether it depends on the hypothesis from the
literature.
"""

import json
import re
from pathlib import Path
from textwrap import fill

from plasTeX.PackageResource import PackagePreCleanupCB
from plastexdepgraph.Packages.depgraph import DepGraph

REGISTRY = {
    node['id']: node
    for node in json.loads((Path(__file__).parent.parent / 'nodes.json').read_text(encoding='utf-8'))
}
plain_dot = DepGraph.to_dot

# (border, background, description)
COLORS = {
    'formalized': ('#157347', '#9fdcb5', 'formalized in Lean, with no hypothesis from the literature'),
    'conditional': ('#157347', '#e3f6e9', 'formalized in Lean, using the hypothesis of smooth equivariant compactifications'),
    'partial': ('#9a6700', '#ffe08a', 'partially formalized; the item says which parts are open'),
    'assumed': ('#b54708', '#ffc9a3', 'hypothesis from the literature, stated in Lean and not proved'),
    'not formalized': ('#6c757d', '#e9ecef', 'not formalized'),
}


def conditional_nodes():
    """The items with a dependency path to an assumed item."""
    found = {}

    def depends(node_id):
        if node_id not in found:
            node = REGISTRY[node_id]
            found[node_id] = node['lean_status'] == 'assumed' or any(
                [depends(dep) for dep in node['uses'] + node['proof_uses']])
        return found[node_id]

    return {node_id for node_id in REGISTRY if depends(node_id)}


CONDITIONAL = conditional_nodes()


def node_colors(node):
    entry = REGISTRY[node.id]
    status = entry['lean_status']
    if status == 'formalized' and node.id in CONDITIONAL:
        status = 'conditional'
    return COLORS[status]


def numbered_dot(graph, shapes):
    """Label the nodes by their number in the paper and, unless complete, Lean status."""
    dot = plain_dot(graph, shapes)
    for node in graph.nodes:
        entry = REGISTRY[node.id]
        label = entry['number']
        if entry['lean_status'] != 'formalized':
            label += rf"\n({entry['lean_status']})"
        dot.get_node(node.id).attr.update(label=label)
    return dot


DepGraph.to_dot = numbered_dot


def render_graph(document):
    graph = document.userdata["dep_graph"]["graphs"][document]
    dot = graph.to_dot(document.userdata["dep_graph"]["shapes"]).tred()
    dot.graph_attr.update(bgcolor="white", pad="0.2")
    dot.node_attr.update(fontname="sans-serif", fontsize="10")
    for node in graph.nodes:
        entry = dot.get_node(node.id)
        title = node.attributes["title"].textContent.strip()
        title = re.sub(r"(?<=[a-z])(?=\d)", " ", title)  # plasTeX drops the ties
        label = entry.attr["label"]
        if title:
            label += "\n" + fill(title, width=30)
        entry.attr.update(label=label, URL=str(node.url))

    output = "dependency-graph.svg"
    dot.write("dependency-graph.dot")
    dot.draw(output, prog="dot")
    return [output, "dependency-graph.dot"]


def ProcessOptions(options, document):
    data = document.userdata["dep_graph"]
    data.setdefault("shapes", {"definition": "box"}).update(hypothesis="hexagon")
    data["colorizer"] = lambda node: node_colors(node)[0]
    data["fillcolorizer"] = lambda node: node_colors(node)[1]
    data["legend"] = [
        ("Boxes", "definitions"),
        ("Ellipses", "results, formulas, examples and remarks"),
        ("Hexagon", "the hypothesis from the literature"),
        ("Dashed arrow", "used in the statement"),
        ("Solid arrow", "used in the proof"),
        *((f'<span style="display:inline-block;width:1.6em;height:1em;vertical-align:middle;'
           f'border:2px solid {border};background:{fill_color}"></span>', text)
          for border, fill_color, text in COLORS.values()),
    ]
    # The package of the renderer extends the legend after parsing; keep only the entries above.
    legend = list(data["legend"])
    document.addPostParseCallbacks(155, lambda: data.__setitem__("legend", legend))
    document.addPackageResource(PackagePreCleanupCB(data=render_graph))
