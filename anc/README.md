# A Proof of the Asymmetric Half-Order Noise Stability Conjecture on the Boolean Cube

Theorem 1.1 gives the one-sided bound for balanced functions. Theorem 1.2 gives the Tsallis mutual information bound for arbitrary means. Section 2 outlines both proofs. The proof of Theorem 1.2 is in Appendix E. Theorem 1.3 is quoted from the companion paper on higher orders. The only TeX source is `HalfStab.tex` in the parent directory. All figures and the bibliography are included in that file. The directories below contain the two separate offline verification packages. The PDF can be compiled independently of either computation.

## Compile from the source root

Use pdfLaTeX with the usual AMS and Latin Modern packages, hyperref, TikZ, mathtools, microtype, cite, fancyhdr, geometry, tabularx and booktabs. Run three passes for references and bookmarks.

~~~sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error HalfStab.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error HalfStab.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error HalfStab.tex
~~~

## Reproduce the finite inequalities

Use a clean extraction. Run these commands separately from the same source root. Keep Python assertions enabled. The balanced suite needs 64-bit little-endian Linux, Python 3.11 or later and GNU g++ with C++20, signed 128-bit integers and the undefined-behavior sanitizer. The Tsallis suite uses the Python standard library for its primary checks and requires g++ only for the optional pair check.

~~~sh
python3 -B anc/balanced/verify.py --jobs 2
python3 -B anc/tsallis/run.py --integrity --cross --pair
~~~

For the five primary Tsallis checks alone, omit `--cross --pair`. The two verification suites and their inputs are independent. Each checks finite inequalities in the associated mathematical argument. Neither verifies the entire analytic proof in a proof assistant.

## Guide to the files

The folder `balanced/` is the original verification package preserved byte for byte. Its driver requires a fixed file inventory. Its success message about all assertions refers only to the balanced theorem. Some notes in this subdirectory use earlier section and theorem numbers. In particular, Corollary 1.2 in the original `balanced/CHECKS.md` is Corollary 7.1 in the article. Table 3 gives the current correspondence for the finite checks.

| Original stage | Location in the integrated article |
| --- | --- |
| contact | Appendix C |
| base | Appendix B.1 |
| product | Appendices B.2 and B.3 |
| near | Appendix D |
| trees | Appendices B.4 and B.5 |

The folder `tsallis/` is the package for Theorem 1.2. Its README maps the primary and additional verifiers to Appendix E. All programs have their own input manifests. The shared mathematical reductions are stated in Section 3. Section 7.2 derives the Shannon comparison using the convexity argument of Javanmard, Mirrokni and Woodruff.

## Notation and references

The binary Tsallis entropy is denoted by ordinary italic b, with the normalization used by Javanmard, Mirrokni and Woodruff: b(t) = 2(sqrt(t) + sqrt(1-t) - 1). The proof outline and the opening of Appendix E describe how the coordinate induction and entropy-production argument for Theorem 1.1 are adapted to unequal prior probabilities.

The bibliography contains 41 cited references. The accompanying `REFERENCES.md` records their primary sources, their role in the article, and the scope of the bibliographic checks.

## Lean 4 formalization

As of 14 December 2026, the separate Lean 4 development verifies the inequality in Theorem 1.1 at all correlations for balanced functions depending on at most twelve coordinates. Work on extending this formalization to arbitrary dimension is in progress. Formalizations of Theorems 1.2 and 1.3 are also in progress. The source archive here contains the Python and C++ finite-inequality verifiers described above; the Lean development is separate.
