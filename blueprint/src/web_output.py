"""Adjust the HTML output of plasTeX.

- plasTeX drops the optional argument of `\\item` in an `enumerate` environment. The template in
  `templates/lists.jinja2s` prints the labels, such as (i) or (a), and `web_output.css` sets them
  as hanging labels.
- plasTeX writes the signs < and > of a formula as groups, which removes the space around them.
- A line break between an inline formula and the punctuation after it is prevented.
"""
from pathlib import Path
import re

from plasTeX.PackageResource import PackageCss, PackagePreCleanupCB, PackageProcessFilecontents, PackageTemplateDir

HERE = Path(__file__).parent
GRAPH_PAGE = Path('dep_graph_document.html')


def adjust(document, text):
    text = re.sub(r'\{\\([lg])t\s*\}', r'\\\1t ', text)
    return re.sub(r'(\\\((?:(?!\\\)).)*\\\)[.,;:)]+)', r'<span class="unbroken">\1</span>', text, flags=re.S)


def adjust_graph_page(document):
    # The page of the dependency graph is written by a template of its own.
    GRAPH_PAGE.write_text(adjust(document, GRAPH_PAGE.read_text(encoding='utf-8')), encoding='utf-8')
    return []


def ProcessOptions(options, document):
    document.addPackageResource([
        PackageTemplateDir(path=HERE / 'templates'),
        PackageCss(path=HERE / 'web_output.css'),
        PackageProcessFilecontents(data=adjust),
        PackagePreCleanupCB(data=adjust_graph_page),
    ])
