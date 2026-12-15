# A Proof of the Asymmetric Half-Order Noise Stability Conjecture on the Boolean Cube

**Author:** Vu Khac Ky  
**Manuscript:** 14 December 2026, 82 pages

This repository contains the manuscript, its LaTeX source, exact-arithmetic verification programs, and selected sources and historical checking records from the Lean 4 formalization.

## Files

| File or directory | Contents |
| --- | --- |
| [HalfStab.pdf](HalfStab.pdf) | Complete manuscript |
| [HalfStab.tex](HalfStab.tex) | Standalone LaTeX source, including the bibliography |
| [Asymmetric_Half_Order_Tsallis_Source.zip](Asymmetric_Half_Order_Tsallis_Source.zip) | Source archive with both verification packages |
| [anc/balanced/](anc/balanced/) | Finite-inequality verifiers for Theorem 1.1 |
| [anc/tsallis/](anc/tsallis/) | Finite-inequality verifiers for Theorem 1.2 |
| [anc/README.md](anc/README.md) | Compilation instructions and correspondence with the appendices |
| [anc/REFERENCES.md](anc/REFERENCES.md) | Bibliographic and attribution checks for the 41 references |
| [lean/](lean/) | Selected Lean sources, a dependency-closed foundation subset, and historical checking records |
| [lean/STATUS.md](lean/STATUS.md) | Exact formalization scope and historical checking evidence |
| [SHA256SUMS](SHA256SUMS) | SHA-256 hashes of the distributed files |

Theorem 1.1 concerns the one-sided half-order comparison for balanced Boolean functions. Theorem 1.2 concerns order-half Tsallis mutual information for arbitrary means. Theorem 1.3 is quoted from the companion manuscript *Higher-Order Noise Stability on the Boolean Cube*.

## Compile the manuscript

Use pdfLaTeX with the standard AMS and Latin Modern packages and the packages listed in [anc/README.md](anc/README.md). Run from the repository root:

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error HalfStab.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error HalfStab.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error HalfStab.tex
```

## Run the finite verification programs

Use Python 3.11 or later with assertions enabled. The balanced suite requires 64-bit little-endian Linux and GNU C++20 with signed 128-bit integers and the undefined-behavior sanitizer. From the repository root:

```sh
python3 -B anc/balanced/verify.py --jobs 2
```

The five primary Tsallis checks use only the Python standard library:

```sh
python3 -B anc/tsallis/run.py --integrity
```

To include the six additional checks and the optional C++20 pair check:

```sh
python3 -B anc/tsallis/run.py --integrity --cross --pair
```

The drivers certify the finite inequalities identified in the paper. Section 8 and the appendices explain their scope and their role in the analytic proofs. Keep the contents of `anc/balanced/` and `anc/tsallis/` intact: their integrity checks depend on the distributed file manifests.

## Lean 4 formalization

The [Lean sources](lean/) currently include **74 browsable modules**. A
**37-module foundation subset** has all its local source dependencies present;
its separate manifest supports source-integrity checks and foundation builds.
The generated source archives needed by the nine theorem entry points are
not yet published. See [source availability](lean/PUBLICATION.md),
[current build instructions](lean/README.md), and
[the precise target statements](lean/TARGETS.md).

The historical completed theorem covers every correlation for balanced
functions with at most twelve active coordinates, in arbitrary ambient
dimension, including equality cases. The transition aggregate certifies
**446 of 1,144 charts**. The remaining 698 charts, extension to arbitrary active
dimension, and unrestricted formalizations of Theorems 1.2 and 1.3 remain in
progress in the 14 December 2026 source snapshot.

The published entry sources match historical Lean checking records. No fresh
Lean compilation was performed for this publication. The current checkout
alone does not contain the complete generated-source dependencies of those
entry points; see [the verification report](lean/VERIFICATION.md).

## Check the downloaded files

Run from the repository root before modifying or rebuilding files:

```sh
sha256sum -c SHA256SUMS
```
