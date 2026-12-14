# A Proof of the Asymmetric Half-Order Noise Stability Conjecture on the Boolean Cube

**Author:** Vu Khac Ky  
**Manuscript:** 14 December 2026, 82 pages

This repository contains the manuscript, its LaTeX source, and the exact-arithmetic programs used to check the finite inequalities in the proofs.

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

The manuscript records the formalization status as of 14 December 2026. The separate Lean 4 development verifies the inequality in Theorem 1.1 at all correlations for balanced functions depending on at most twelve coordinates. Extension to arbitrary dimension and formalization of Theorems 1.2 and 1.3 are in progress. This repository snapshot contains the manuscript and the Python/C++ verification packages; it does not contain the separate Lean development.

## Check the downloaded files

Run from the repository root before modifying or rebuilding files:

```sh
sha256sum -c SHA256SUMS
```
