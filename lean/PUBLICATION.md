# Source availability

**Publication date: 15 December 2026. Source snapshot: 14 December 2026.**

This update publishes selected source files and historical checking records.
The generated source archives are not yet included in the repository.

| Material | Available in this update |
| --- | --- |
| Directly browsable Lean modules | 74 |
| Modules whose entire local import closure is present | 37 |
| Completed theorem entry sources described in `TARGETS.md` | All nine source files are present; their full dependency closures are not |
| Generated-source archives | Not yet published: 41 logical archives, comprising 460 parts |
| Fresh Lean compilation during this publication | Not performed |

The 37-module foundation subset consists of the 35 `HalfOrder.Cert` modules,
`HalfOrder.Spec`, and `SortedChord52`. Its local source hashes and import graph
are checked by [published-source-manifest.json](published-source-manifest.json).
It includes reusable certificate lemmas and definitions, and does not include
any of the nine completed theorem entry modules as a build target.

The other browsable sources and sanitized historical records allow readers to
inspect the statements, reductions, and recorded checks. Their presence does
not make the nine theorem targets reproducible from this checkout alone.
In particular, the full unrestricted formalization of Theorem 1.1 remains
unfinished in this snapshot; the local unbalanced results do not establish an
unrestricted formalization of the Tsallis theorem.

## Which manifest to use

- `published-source-manifest.json` describes the 37-module foundation subset
  currently available with all its local imports. Use it for the current
  source-integrity check, compilation plan, or foundation build.
- `source-manifest.json`, `source-hashes/`, and `archives.json` describe the
  complete prepared snapshot of 26,879 modules. They retain its source hashes
  and archive layout for a subsequent source publication.
- `release-checks.json` records checks of that complete prepared snapshot,
  together with an explicit current-availability record. Those packaging
  checks are not a new Lean compilation.
- The root `SHA256SUMS` covers only files actually present in this commit.

Without the generated sources, `unpack.py`, the default full-source
`build.py --check-sources`, and builds of the nine theorem entry targets cannot
complete. Use the foundation commands in [README.md](README.md) for this update.

