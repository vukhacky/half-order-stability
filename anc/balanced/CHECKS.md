# Proof dependencies and finite assertions

Read the statements and derivations in HalfStab.tex together with this index. All rows are required for a complete run. Counts describe the supplied data. No count by itself verifies coverage. The checker produces results directly, without trusting any reference log.

## From the theorem to the elementary tests

The numbering is that of HalfStab.tex. The proof of a statement may call an auxiliary bound which is later established separately. All inductions decrease the stated dimension or the indicated secondary index.

| Claim | Immediate dependencies | How they are used |
|---|---|---|
| Theorem 1.1 | Proposition 4.1, Corollary 9.2, Proposition 10.1, exact joins and endpoint identities | Apply the middle estimate to the complement. Transfer from 9/10 to the left. Overlap at the right is 7729/10^10 in flip probability |
| Corollary 1.2 | Theorem 1.1 and Section 3.2 | Interpolate the square-root and second-moment comparisons by matching values and derivatives at both coordinate posteriors. No additional finite test is used |
| Lemma 3.1 | Pairing the two orientations, strict concavity and full support | Sorting preserves the mean and decreases the functional. Each equality-preserving operation acts by a cube symmetry |
| Lemma 3.2 | Counting levels of the sum of active signs | The least positive influence has the stated piecewise affine upper bound |
| Section 3.2 | Parseval and the degree-two coefficients of the square of a linear form | A balanced sign with no mass above degree one is a signed coordinate |
| Proposition 4.1 | Lemmas 3.1, 3.2, 4.2, 5.1, Proposition 8.1 and Section 5.1 | For fixed p in one band the same polynomial applies to both biased children. The strict gain at every feasible nonterminal split gives strictness at balance |
| Lemma 4.2 | Lemmas 3.1 and 3.2, two-point contrast, control of the profile, five-sign base and Section 7 | A second induction controls the product for reflected posteriors |
| Small-cube test in Section 5.1 | Lemma 3.1, strict curvature, ordered filters on seven signs | Exact enumeration with dummy signs at the end. Histograms give simultaneous bounds over the whole interval of p |
| Lemma 5.1 and transfer to the negative end | Lemmas 3.1 and 3.2, contrast for K, smoothed moments, recurrence, four-sign base and four transfer polynomials | The height bound holds on the full range of means. It permits stopping before a child leaves the main domain |
| Proposition 8.1 | Lemma 3.2, supporting inequalities using Lemma 4.2, posterior caps and the strict transition | The coefficients depend only on the parent parameters. The proof takes expectations after choosing them. No positive cutoff on the least influence is imposed |
| Corollary 9.2 | Lemma 9.1 and continuity at interior points | A rightmost nonpositive point to the left of 9/10 would have a nonnegative right derivative |
| Lemma 9.1 | Section 3.2, the two identities at a zero, the Dirichlet form and Lemma 9.3 | A nonzero spectral pair above the first level makes the derivative strictly negative |
| Lemma 9.3 | One rational parametrization, scalar and matrix coefficient tests, a pointwise determinant and the two tail seeds | Positivity at degrees seven and eight propagates by parity. The check is uniform in dimension |
| Proposition 10.1 | Lemma 3.1, Lemma 10.6, table joins, the strict knot and the final chord | Induct first on dimension, then from finer to coarser grids. Undo sorting only at equality |
| Lemma 10.2 | Profile polynomials and one-variable or multivariable sign tests | Supplies the uniform bounds on the auxiliary coordinate and the functions of the signed mean |
| Lemma 10.3 | Lemma 10.2, coordinate differences, conditional expectations and noise differentiation | Gives the lower differential inequality used in the heat estimate |
| Lemma 10.4 | Lemma 10.3, polynomial comparison and an integrating factor | Gives estimates at every noise level in the tested ranges, including the limit at zero |
| Section 10.4 and Lemma 10.5 | One and two restrictions, elementary square-root supports and tangent bounds | They give lower rows with nonnegative coefficients on the true descendant costs |
| Lemma 10.6 | Lemmas 10.2 to 10.5, the one-coordinate estimate, common mixtures, lower dimensions and table interpolation | Enumerate the exact physical domain. One mixture per polytope works on the entire polytope and across all required noise intervals |


## Assertions checked by the program

| Mathematical assertion | Implementation and input | Acceptance criterion |
|---|---|---|
| Correlation range | verify.py, joins, models/bands.txt | Rational endpoints 1/500, 1/200, 1/80, 1/40, 1/20. The squared near endpoint is 20007729/10000000000 |
| Model identities and posterior concavity | base/check.py, load, polynomial, positive, models/up*.txt | Every row sum and degree restriction holds. Bernstein lower bounds are strictly positive on all four rectangles |
| Seven-sign stopping rule | base/seven.cpp, scan, verify, kernel. Input is generated by base/check.py, seven | 44,315 distinct filters by construction on each band, 34 out of range, 3 algebraic cases, 44,278 strict tests. Thresholds use the number of ones directly. Counts at 32, 33, 95, 96 are 218, 238, 238, 218 |
| K contrast and all-mean height | base/stop.cpp, contrast, minimum, recurrence, four. Parameters from base/check.py, heights | Four full ranges of p, all ordered pairs, 166 nonconstant increasing tables on four signs, all m and x up to C5. Positive denominators, feasible coefficients and strictly positive residual |
| Transfer to the negative end | base/check.py, polynomial, positive | Both branches and both endpoints of the reciprocal parameter for every mean in [-.83,-.635] |
| Product kernel and contrast | product/check.py, curvature. product/inequalities.cpp, kernel, test, pairrec | Positive polynomial sign. Three charts including the continuous extension to the origin cover all ordered pairs in eight bands |
| Profile polynomial and curvature | product/profile.py, profile, bernstein, make. models/spline.txt | 57 pairs of values and slopes, derivative signs and curvature on all 56 cubic pieces. All 1,025 value and derivative enclosures computed from the spline |
| Product transfer | product/inequalities.cpp, loadgrid, fun, curvature, envelope, control, op | A common control at both noise endpoints of each box |
| Five-sign product base | product/five.py, tables, basis, bounds, reflected, run. product/profile.py, profile | 7,581 increasing sets, 119 shifted, 3 algebraic cases. All 116 strict tests by Bernstein coefficients and directed integer roots at scale 2^110, 2,244 closed leaves |
| Auxiliary directed arithmetic | interval.hpp and base/seven.cpp | Scales 2^46 and 2^48. All required children certified. An indeterminate sign cannot be accepted |
| Source cover and supports | trees/check.py, geometry, prices, inputs, payload, tables. trees/up*.txt | Exact equality with the generated index set of 286 rows per band, child domains, nonnegative support entries and integer square roots at all 9,152 corners, both weights above 1/20 on the full cell, 4,576 profile bounds, all coefficient shifts |
| Middle transition | trees/state.hpp, transition.hpp, posterior.hpp, dyadic.hpp, tree.cpp, rec, qpos, surface, assess | 1,144 full unit boxes, every leaf excluded by the two dimension bounds and no-flip probability or strictly positive. Dyadic scale 2^49 |
| Derivative at a contact with positive correlation | contact/check.py, assertions, raw, project, form, cross, chi_test, square_test, posdef. contact/weights.txt | One closed interval. Exact rational parametrization over Q(√2), 31 scalar coefficients, 233 matrix intervals and 494 pointwise rectangles, with tail tests in degrees 7 and 8 |
| Heat and scalar comparisons | near/algebra.py, near/thermal.py. near/data/profiles | Exact polynomial and derivative tests for four prices, including implications, the edge estimate, barrier and normalizing factors |
| Thermal supports and tangents | near/thermal.py, heat, tangents | All affine corrections, 242,752 thermal entries on two fine grids, and 50,688 pairs of global tangent bounds regenerated |
| Grids, angle inequalities and mixtures | near/check.py, near/mesh.cpp, near/angular.hpp, near/arithmetic.hpp. near/data/F* | 61,952, 23,040, 47,616 and 194,560 triangles. All 327,168 covered. All remaining affine tests checked at vertices with one feasible mixture per polytope |
| Balanced equality | near/check.py, tables, final coarse-row and edge tests | Strict balanced knot at 94/96 and upper-slice multiplier at least 103/100. The chord estimate and strict sorting in the manuscript finish the proof |

The assertion on every admissible source is universal over finite dimension. The three stopping sizes and four grid levels do not impose an upper bound on dimension. In the contact estimate, the numerical tail tests are the seeds of a monotonicity argument for every higher degree.

