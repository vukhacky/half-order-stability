# Asymmetric half-order noise stability on the Boolean cube

The paper gives the analytic proof. This directory contains every input to the verifier. The paper itself is distributed separately. The verifier proves the finite assertions listed in CHECKS.md. It assumes no previously computed signs. No optimizer or Internet connection is required.

## Replay

Keep these files together in a clean directory on 64-bit little-endian Linux. Use CPython 3.11 or later, GNU g++ with C++20, signed 128-bit integers and the undefined-behavior sanitizer including its runtime. No third-party Python packages are required. Use a writable temporary directory on a filesystem that permits execution. Allow about 1 GiB of free RAM and 250 MiB of temporary space, plus the normal system requirements of the compiler. The compiler is invoked in the foreground before concurrent workers start. For limited memory use one worker.

Run this command at the directory containing this file.

```bash
python3 -B verify.py --jobs 2
```

The last line must say `PASS: all finite assertions of HalfStab.tex` and the exit code must be zero. The console output is also written to verify.log, overwritten on each invocation. This log is never read to accept a check. An interrupted process, an incomplete subdivision, an arithmetic failure or any nonzero child termination invalidates the run. Re-run from the beginning after correcting a problem. The verifier rejects optimized Python, unknown options, missing inputs, symlinks and unexpected files, with the exception of the generated log. Do not compile the paper into the verification directory before replay.

The five stages check the contact inequality, the stopping rules, the product inequality, the high-correlation estimate and the middle-range transition in that order. Each stage produces progress lines. The last stage normally dominates elapsed time. The job limit affects the product and transition stages. It does not change the required domain. The process reports maximum RSS among individual children in KiB, not the sum across concurrent workers. Compiler and processor differences can affect floating-point proposals, subdivision counts and run time. All accepted signs are certified by integer arithmetic. If a proposed split does not succeed and a limit is reached, the run fails.

## Reading and auditing

1. Start with Theorem 1.1 and the proof by reduction. The three correlation ranges overlap at exact rational endpoints. The contact estimate only requires a zero of the deficit.
2. Use CHECKS.md to locate the finite assertions. The model tables are part of the specification. In particular, the band-dependent polynomials, the table heights and all supporting coefficients are subjected to the relevant inequalities before use.
3. SHA256SUMS lists every file except itself and the generated log. The driver also checks the combined digest of the stage sources and the driver with its digest field blanked. This catches inadvertent changes after regenerating the manifest. Independent review of the driver and mathematical arguments remains essential. Verify the outer archive digest against a trusted copy when authenticity matters.
4. For modifications to the proof, work on a copy. A changed verified source requires review, renewal of the combined code digest in verify.py and regeneration of SHA256SUMS. The code digest is SHA-256 on the concatenation in path order of lines of the form "path SPACE sha256 LF" over .py, .cpp and .hpp files. For this calculation only, replace the digest value in verify.py by the eight ASCII characters __CODE__ before computing its file hash. Do not alter either for a normal run. Changes to data need only a new manifest to reach the semantic tests.

## Scope of the result

A successful run certifies the finite inequalities and their domains. The analytic reductions in the paper explain why they imply the theorem in every finite dimension. The verifier does not formalize these reductions. No proof assistant, external service, stored verdict or optimization routine is invoked. Every input except SHA256SUMS itself is listed in that manifest.
