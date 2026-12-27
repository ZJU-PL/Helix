# Configuration file for the Sphinx documentation builder.
# Build locally with: sphinx-build -b html docs docs/_build/html

import datetime

project = "Helix"
copyright = f"{datetime.date.today().year}, the authors of Helix"
author = "The authors of Helix"
release = "0.1.0"

extensions = [
    "sphinx.ext.autosectionlabel",
    "sphinx.ext.mathjax",
]

autosectionlabel_prefix_document = True

exclude_patterns = ["_build", "Thumbs.db", ".DS_Store"]

html_theme = "sphinx_rtd_theme"
html_theme_options = {
    "navigation_depth": 4,
}
html_show_sourcelink = False
