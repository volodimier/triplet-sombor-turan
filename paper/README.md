# A quantitative Turán theorem for the triplet Sombor index

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Lean statements](../Challenge.lean) · [Local verification](../Palomar-Checks.txt)

The five-page research note states the theorem, gives the proof and illustrates the gap between the winning score and the best other score. Page 5 maps the claims to the five Lean declarations. The six-vertex table uses the integer intervals printed by [the exhaustive test](../tests/exhaustive.cpp) in [Verification.txt](../Verification.txt).

## Rebuild the PDF

Run these commands from this directory. The diagrams are drawn in TikZ and need no image files. The second pass resolves the equation numbers and bookmarks.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

The checked PDF used pdfLaTeX from TeX Live 2025, Latin Modern and AMS fonts, geometry, amsmath, amssymb, booktabs, xcolor, fancyhdr, microtype, TikZ and hyperref. The build used `SOURCE_DATE_EPOCH=1797724800`. Font and TeX versions can change the PDF bytes.
