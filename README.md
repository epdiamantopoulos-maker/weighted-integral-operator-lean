# Lean companion to *Semigroup reparametrizations and Hardy space norms of a class of weighted integral operators*

[![Lean CI](https://github.com/epdiamantopoulos-maker/weighted-integral-operator-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/epdiamantopoulos-maker/weighted-integral-operator-lean/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/github/1500788682.svg)](https://doi.org/10.5281/zenodo.25334784)

Machine-checked algebra for the article by E. A. Diamantopoulos (Department of Electrical and
Computer Engineering, Democritus University of Thrace). Each Lean theorem checks a computation
of the paper; the table below lists where.

## What is checked

The algebra: matrix identities, the composition rules of Möbius maps and of the operators
`Λ_N f = f∘γ_N/(cz+d)`, the change-of-variable identities, the table of classical operators,
the case computations of the classification, the projections and Möbius covariance of the
family `𝒪_{a,r₂}`, and the matrix computations behind the results on `H²`.

All identities are proved over an arbitrary field `K` (the paper uses real matrices and a
complex variable `z`, a special case); a few use `CharZero K` (division by 2) and one uses an
ordered field. Equations with denominators are often stated cross-multiplied, or with the
nonvanishing of the denominators as hypotheses. Where a step involves `exp`, `sech` or a
derivative, the algebra is checked after naming these quantities (for instance `y = e^r`, or
`u'` with the relation it satisfies) and stating their relations as hypotheses.

**Not** formalized: integrals, limits, derivatives, matrix exponentials, the Hardy space `H²`
(boundedness, adjoints and norms of operators, strong continuity), and the geometric
arguments (for instance, that a map sends the disc into itself).

## Building

```
lake exe cache get            # download the precompiled Mathlib
lake build
python3 scripts/check_axioms.py
```

Toolchain: Lean 4.37.0; Mathlib commit `14131a9`. The build has no errors and no `sorry`;
`scripts/check_axioms.py` runs `#print axioms` on every theorem and confirms that each depends
only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The build also
prints notes from Lean suggesting the `module` keyword for files that import Mathlib; they do
not affect the results. GitHub Actions runs the same build and `scripts/check_axioms.py` on
every push (`.github/workflows/ci.yml`).

## Files

- `Semigroup/Common.lean`: 2×2 matrices by their entries, `γ_N(z) = (az+b)/(cz+d)`, the
  operators `Λ_N`, the polynomial `Q_N`, `N† = [[a,-c],[-b,d]]`, and the projections `E_p` of a
  pair `(p, q)`.
- `Semigroup/PartI.lean`: Part I, Sections 2–5.
- `Semigroup/PartII.lean`: Part II, Sections 6–9.
- `Semigroup/PartIII.lean`: Part III, Section 10.
- `scripts/`: `sync_numbers.py` and `paper_map.txt` (the table below), `check_axioms.py`.
- `CITATION.cff`: citation metadata, used by GitHub ("Cite this repository") and by Zenodo.

## Where each computation is checked

<!-- BEGIN TABLE -->
### Part I: the maps and the operators as a semigroup (Sections 2–5)

| Paper | What is checked | Lean |
|---|---|---|
| Section 2 | `γ_{MN} = γ_M ∘ γ_N`; the denominators multiply | `mob_mul`, `den_mul` |
| Eq. (5) | `γ_N(z) = z − Q_N(z)/(cz+d)` | `mob_eq_sub_Q` |
| Section 2 | zeros of `Q_N` and eigenvectors of `N`; `Q_N` at `∞`; `Q_N` is linear in `N`; `Q_N ≡ 0` exactly when `N` is a multiple of `I` | `Q_eq`, `eigvec_iff`, `Q_at_infty`, `Q_add`, `Q_smul`, `Q_one`, `Q_zero_iff` |
| Section 2 | `Λ_{κN} = κ⁻¹ Λ_N` | `Λ_smul` |
| Lemma 2.1(i) | `Λ_N(Λ_M f) = Λ_{MN} f` | `Λ_comp` |
| Lemma 2.1(ii) | the derivative `−Q_X f′ − (x₂₁z + x₂₂) f`, as a first-order identity | `first_order`, `one_add_smul` |
| Eq. (6) | `det P = (v − u) D₀ D₁`; `γ_0 = u` and `γ_1 = v` | `det_P`, `P_endpoints`, `frac_lin` |
| Eq. (7) | `D_t = K((1−t)v + tu, z)`; then `D_t K(γ_t, z) = K_u K_v` (condition (C3)) and `det P = (v − u) K_u K_v` | `Dt_eq_Ker`, `Dt_mul_Ker`, `det_P_kernel` |
| Lemma 3.1 | proof: the only zero of `K(·, z)` is `γ_∞(z)` | `Ker_zero` |
| Eq. (11) | `γ_t − u = tK_u(v − u)/D_t` and `v − γ_t = (1−t)K_v(v − u)/D_t` | `gamma_sub_u`, `v_sub_gamma` |
| Table 1 | the five classical operators: `N_t` and `D_t` are the rows of `M(t)`; the values of `τ` | `table_C`, `table_A`, `table_J`, `table_H0`, `table_H`, `table_tau` |
| Theorem 4.2 | proof: `Q_{M(t)} = δQ`; Cayley–Hamilton; `e^{rṀ} = α M(τ + β/α)`; `det M(t)` | `Q_normalized`, `cayley_hamilton`, `exp_as_M`, `det_normalized` |
| Corollary 4.3 | no matrix `M_ℋ(τ)` is a multiple of `I` | `hilbert_no_identity` |
| Eq. (17) | the matrix equation in the proof of Proposition 4.4 | `M_ode` |
| Proposition 4.4 | the example after the proposition | `example_dilation` |
| Section 4 | the projections `E_p` and `E_q`; products of `λ_pE_p + λ_qE_q` (Eq. (18)) | `Ep_add_Eq`, `Ep_mul_Eq`, `Ep_idem`, `Ep_vectors`, `spectral_mul` |
| (N1) | normal form for two fixed points, also with `q = ∞` | `N1`, `N1_infty` |
| (N2) | normal form for a double fixed point | `N2` |
| Lemma 4.5 | the eigenvalues of `M(t) = I + δṀ` | `eig_normalized` |
| Theorem 5.1 | the example after the theorem (a nonconstant common factor) | `example_g` |

### Part II: the operators of semigroup type (Sections 6–9)

| Paper | What is checked | Lean |
|---|---|---|
| Theorem 6.1 | the cases (I)–(III) and the functions `m` and `c`; `D̂_t` (Eq. (20)) | `caseI`, `caseII_two`, `caseII_one`, `caseIII`, `m_values` |
| Lemma 7.1 | the ratio `(γ_t − u)/(v − γ_t)`; Eq. (22) at the endpoints (Eq. (21)); `D_t = g D̂_t` | `ratio_hat`, `interp_endpoints`, `D_N_factor` |
| Theorem 7.2, case (I) | the kernel (Eq. (23)), `A(ζ)`, `τ`; the zero of `A` lies between `p` and `q` | `classI_kernel`, `classI_A`, `classI_tau`, `classI_zero_between` |
| Theorem 7.2, case (II) | `d = 1` and `K = g(ζ − q)`; a single fixed point is impossible | `classII`, `classII_d`, `classII_one` |
| Theorem 7.2, case (III) | `d = 1` and `K ≡ g` | `classIII` |
| Theorem 8.1 | proof: `Φ_rΦ_s = Φ_{r+s}`, `det Φ_r = 1`, the weight of `Λ_{Φ_r}`; the matrices `M̂(t)` | `Φ_mul`, `det_Φ`, `den_Φ`, `Mhat_I`, `Mhat_II`, `Mhat_III` |
| Proposition 9.1 | the kernel of `𝒫_b`, `𝒫_0 = −H₀`, and `τ` | `Pb_kernel` |
| Theorem 9.2 | proof: `K_u`, `K_v`, the eigenvalues, `M_b(t)`, `E_{±1}`, the change of parameter | `Pb_KuKv`, `Pb_matrix`, `Pb_reparam` |
| Proposition 9.3 | `𝒫_b` is not a resolvent | `Pb_nonresolvent`, `Pb_coeff` |
| Theorem 9.5 | Eq. (24) and the generator | `O_matrix`, `O_generator` |
| Corollary 9.8 | the generators and the differential equations of `𝒞` and `𝒥` | `O_classical`, `O_odes` |
| Theorem 9.10 | the maps `γ_t(z) = p + a₁(t)(z − p)`, their matrices and determinants | `Ru_maps` |
| Proposition 9.11 | `ℛ_u` is a resolvent only if `λ₁ = 0` | `Ru_resolvent`, `Ru_resolvent'`, `Ru_values` |
| Lemma 9.14 | proof: `E′_{a′} S = S E_a` and `E′_{r′} S = S E_{r₂}`, for finite points and for `∞`; the operator identity | `Eproj_eq`, `Eproj_smul`, `det2_mulVec`, `Eproj_conj`, `add_smul_mul`, `covariance_matrix`, `covariance_Lambda`, `mulVec_vec`, `mob_sub`, `covariance_finite`, `covariance_to_inf` |
| Corollary 9.15 | `Ô_{0,1} = 𝒞`, `Ô_{1,∞} = 𝒜`, `Ô_{1,−1} = −2𝒥`; the maps of the proof; `φ` preserves the disc and the position relative to the unit circle | `classes_representatives`, `classes_maps`, `disc_identity` |

### Part III: the Hardy space H² (Section 10)

| Paper | What is checked | Lean |
|---|---|---|
| Section 10 | `(MN)† = N†M†`, `(N†)† = N`, `det N† = det N` | `dag_mul`, `dag_dag`, `det_dag`, `dag_smul` |
| Proposition 10.1 | proof: `Λ_{N†} k_w = k_{γ_N(w)}/(c w̄ + d)` | `adjoint_kernel` |
| Corollary 10.2 | `tr(NN†)` and `det(NN†) = (det N)²`; the matrix `R` of the proof | `tr_NNdag`, `det_NNdag`, `R_matrix` |
| Theorem 10.3(ii) | `Q_{X†}(±1) = Q_X(±1)` | `Q_dag_pm1` |
| Theorem 10.3(iii) | `X† = X` and `X† = −X` | `dag_eq_self_iff`, `dag_eq_neg_iff` |
| Proposition 10.4 | after the proposition: maps that fix `1` have `tr(NN†) = 2 det N`; `λ(t)` for the five classical operators; `M_𝒞(t)† = M_𝒜(t)` and `M(t)† = M(1−t)` | `fixes_one`, `classical_lambda`, `classical_dag` |
| Eq. (27) | the matrices `X` of the classical semigroups satisfy the condition | `classical_X`, `classical_inward` |
| Corollary 10.5 | proof: the reduction of `−1` to `1`; `SS† = (1 − w₀²)I`; `det M(t)` in (i)–(iii); the eigenfunctions of `ℛ_u` and the value `2/(1 + √λ₁)`; the test functions for `𝒥` | `det_smul`, `R_reflect`, `fixes_neg_one`, `exact_S`, `exact_S_cases`, `exact_dets`, `exact_Ru_eigen`, `exact_Ru_value`, `exact_J_test`, `exact_J_homogeneous` |

### Numbered results with no Lean counterpart

These are analytic or geometric statements (integral formulas, convergence,
boundedness, which maps send the disc into itself), or definitions and remarks
whose algebra reduces to results checked above.

- Definition 4.1 (Semigroup reparametrization)
- Lemma 6.2 (Self-maps of the disc)
- Remark 8.2 (The multiplicative form)
- Proposition 9.4 (The well-posed members of family (II))
- Proposition 9.6 (A resolvent formula in family (II))
- Corollary 9.7 (A differential equation for the whole family)
- Proposition 9.9 (The well-posed members of family (III))
- Remark 9.12 (The well-posed operators are averages of self-maps)
- Remark 9.13 (Operators with the same fixed points)
<!-- END TABLE -->

## Keeping the numbers in step with the paper

Each Lean docstring names the place in the paper both by number and by LaTeX label, for
instance ``Lemma 2.1(i) (`lem:Lambda`)``. After the paper is recompiled,

```
python3 scripts/sync_numbers.py path/to/paper.aux
```

updates the numbers in the docstrings and regenerates the table above from
`scripts/paper_map.txt`; with `--check` it only reports what would change.

## Citation and license

Please cite the article; to cite the code itself, use `CITATION.cff`. Each release is archived
at Zenodo with its own DOI: version 1.0.0 is
[10.5281/zenodo.25334785](https://doi.org/10.5281/zenodo.25334785), and
[10.5281/zenodo.25334784](https://doi.org/10.5281/zenodo.25334784) always resolves to the latest
version.

Copyright 2026 Epameinondas A. Diamantopoulos. Released under the Apache License 2.0 (see
`LICENSE`), the license of Lean and Mathlib.
