# Appendix E of A Proof of the Asymmetric Half-Order Noise Stability Conjecture on the Boolean Cube

Theorem 1.2 concerns Boolean indicators of arbitrary mean. The half-order entropy used here is twice the sum of the two square roots minus two. The program checks the finite inequalities of the proof. The two cited results are Lemma 4.15(2)(S1) and Theorem 3.10 of [Javanmard, Mirrokni and Woodruff, arXiv:2612.11578v1](https://arxiv.org/pdf/2612.11578v1). The optional C++20 verifier covers the relevant four cells of the former. The latter supplies the high-correlation range and is taken as an external input.

## Reproduction

Run the first command from this directory for the primary checks. The second command also launches the six cross-checks and the optional two-point comparison. Use Python 3.11 or later with assertions enabled. The optional C++20 program uses GNU g++ with signed 128-bit integers. No network or third-party Python packages are required.

~~~sh
python3 -B run.py --integrity
python3 -B run.py --integrity --cross --pair
~~~

The driver rejects a failed child process. The final line should read `All requested finite checks passed.` on success. The checks use the inputs in the archive. The records in `logs/` are for comparison only. The option `--logs` replaces those records and is intended for a working copy. The manifest covers all distributed files in this directory except itself.

## Correspondence with the proof

| File | Assertion checked |
| --- | --- |
| `profiles/verify.py` | Appendix E.1. Chebyshev profiles from `bands.json`, 13 bands, induction on active coordinates with a three-bit base, and the even-part comparison. The five output keys S2, Ts, S4, C, S3 count the positivity, even-part, base, derivative and induction checks. |
| `profiles/verify_anchor.py` | Appendix E.1. The extra row in `anchor.json` contains the crossover probability 9/50. A four-bit base verifies the stronger relative correction at correlation 16/25. |
| `contact/w1_check.py` | Appendix E.2. The 15 rows in `w1_data.json` give first-level Fourier bounds for all dimensions. Each row uses 5,120 intervals and a tail estimate. |
| `contact/verify_contact.py` | Appendix E.3. The 105 rows in `params.json` cover absolute signed means from 0.07 to 0.90. There are 20,231 rectangles and 105 energy polynomials. A supplementary run of the same pointwise test checks the small-bias inequality in the original normalization. |
| `contact/central_check.py` | Appendix E.4. The small-bias scalar inequality has 16,565 rectangles in the rescaled normalization. The large-coordinate estimate uses 390 closed intervals. |
| `checks/profiles_again.py` | Interpolation from rational nodes and a separate Walsh-transform implementation of the base cases. |
| `checks/point_again.py` | Direct midpoint lower bounds on the secant of the primitive, using 285,631 rectangles. |
| `checks/energy_again.py` | Exact Newton interpolation of degree at most 19 and a Bernstein coefficient test for all 105 strips. |
| `contact/verify_scale.py` | Compares the integer polynomials of the main checker to a separate rational evaluation and tests the transformed coefficients by binomial expansion. |
| `checks/hc_again.py` | Bounds the two negative powers of 20 by a truncated exponential series on each of the 390 intervals. |
| `checks/w1_again.py` | Chebyshev recurrence with an explicit error bound on 10,240 intervals per row and a separate exponential estimate. |
| `checks/verify_pair.cpp` | Optional implementation of the two-point input on 172,816 terminal boxes across four cells. |

The five primary programs are run together. In particular the contact check takes the trigonometric bounds as inputs and verifies their use. The separate first-level check validates those bounds. Likewise the anchor program imports the profile routines. All alternative implementations use the same proposed witnesses.

## Notation

The intermediate kernel is G_mid in Appendix E and G in checks/pair.md. The barrier in Lemma E.4 is theta(m,rho). The routine change in contact/verify_contact.py evaluates its scaled polynomial. The function called weight evaluates the envelope in Lemma E.3. The letter q used for a local exponent in the code has no connection to the channel retention probability.

Equation (E.14) is the pointwise estimate. The polynomial inequality is (E.15). The small-bias proof rescales both sides by four, as explained in Appendix E.4.2. The scalar inequality in (E.17) is checked by contact/central_check.py and also in the unscaled units by contact/verify_contact.py.
