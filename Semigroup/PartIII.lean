/-
Copyright (c) 2026 Epameinondas A. Diamantopoulos.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Semigroup.PartII

/-!
# Part III (Section 10 (`sec:hardy`)): the Hardy space `H²`

The algebra behind Section 10 (`sec:hardy`): the matrices `N† = Π Nᵀ Π`, the adjoint formula
of Proposition 10.1 (`prop:adjoint`), the eigenvalues of `NN†`, the semigroup criteria of
Theorem 10.3 (`thm:hardy-sg`), and the matrix computations in the proof of Corollary 10.5
(`cor:exact-norms`). The operator theory on `H²` itself (boundedness, adjoints, norms, strong
continuity) is not formalized.
-/

namespace Semigroup.PartIII

open Semigroup Semigroup.M2 Semigroup.PartI Semigroup.PartII

variable {K : Type*} [Field K]

/-! ## Section 10 (`sec:hardy`): the matrices `N†`

`(MN)† = N†M†`, `(N†)† = N`, `det N† = det N` (Section 10 (`sec:hardy`)). -/

theorem dag_mul (M N : M2 K) : dag (M * N) = dag N * dag M := by ext <;> simp <;> ring
theorem dag_dag (N : M2 K) : dag (dag N) = N := by ext <;> simp
theorem det_dag (N : M2 K) : det (dag N) = det N := by simp [det]; ring
theorem dag_smul (k : K) (N : M2 K) : dag (k • N) = k • dag N := by ext <;> simp

/-- Corollary 10.2 (`cor:norm`) and its proof: `tr(NN†) = a² + d² - b² - c²` and
`det(NN†) = (det N)²`. -/
theorem tr_NNdag (N : M2 K) : tr (N * dag N) = N.a ^ 2 + N.d ^ 2 - N.b ^ 2 - N.c ^ 2 := by
  simp [tr]; ring
theorem det_NNdag (N : M2 K) : det (N * dag N) = det N ^ 2 := by simp [det]; ring

/-- **Proof of Proposition 10.1** (`prop:adjoint`), with `w̄` a free variable (`= conj w`) and
`k_w(z) = 1/(1 - w̄ z)`: `Λ_{N†} k_w(z) = 1/((-bz+d) - w̄(az-c))`, and this equals
`k_{γ_N(w)}(z)/(c w̄ + d)`, since `conj γ_N(w) = (a w̄ + b)/(c w̄ + d)` for real `N`. -/
theorem adjoint_kernel (N : M2 K) (wb z : K)
    (h1 : N.c * wb + N.d ≠ 0) (h2 : den (dag N) z ≠ 0)
    (h3 : (N.c * wb + N.d) - (N.a * wb + N.b) * z ≠ 0) :
    Λ (dag N) (fun ζ => 1 / (1 - wb * ζ)) z =
      (1 / (1 - (N.a * wb + N.b) / (N.c * wb + N.d) * z)) / (N.c * wb + N.d) := by
  have step1 : ∀ n D : K, D ≠ 0 → D - wb * n ≠ 0 →
      (1 / (1 - wb * (n / D))) / D = 1 / (D - wb * n) := by
    intro n D hD hn; field_simp
  have step3 : ∀ A C : K, C ≠ 0 → C - A * z ≠ 0 →
      (1 / (1 - A / C * z)) / C = 1 / (C - A * z) := by
    intro A C hC hA; field_simp
  simp only [Λ, mob, den, dag_a, dag_b, dag_c, dag_d] at *
  have h4 : -N.b * z + N.d - wb * (N.a * z + -N.c) ≠ 0 := by
    intro h0; apply h3; linear_combination h0
  rw [step1 _ _ h2 h4, step3 _ _ h1 h3]
  congr 1; ring

/-- `Q_{X†}(±1) = Q_X(±1)` (Theorem 10.3(ii) (`thm:hardy-sg`)). -/
theorem Q_dag_pm1 (X : M2 K) : Q (dag X) 1 = Q X 1 ∧ Q (dag X) (-1) = Q X (-1) := by
  constructor <;> simp [Q] <;> ring

/-- Theorem 10.3(iii) (`thm:hardy-sg`): `X† = X` iff `x₂₁ = -x₁₂`; `X† = -X` iff `x₁₁ = x₂₂ = 0`, `x₂₁ = x₁₂`. -/
theorem dag_eq_self_iff (X : M2 K) : dag X = X ↔ X.c = -X.b := by
  constructor
  · intro h; have := congrArg M2.c h; simp at this; linear_combination -this
  · intro h; ext <;> simp [h]

theorem dag_eq_neg_iff [CharZero K] (X : M2 K) :
    dag X = (-1 : K) • X ↔ X.a = 0 ∧ X.d = 0 ∧ X.c = X.b := by
  constructor
  · intro h
    have ha := congrArg M2.a h; have hb := congrArg M2.b h; have hd := congrArg M2.d h
    simp at ha hb hd
    refine ⟨?_, ?_, ?_⟩
    · have : (2 : K) * X.a = 0 := by linear_combination ha
      simpa using this
    · have : (2 : K) * X.d = 0 := by linear_combination hd
      simpa using this
    · linear_combination hb
  · rintro ⟨ha, hd, hc⟩; ext <;> simp [ha, hd, hc]

/-- After Proposition 10.4 (`prop:hardy-I`), used in Corollary 10.5 (`cor:exact-norms`):
when `γ_N` fixes `1` (`a + b = c + d`), `tr(NN†) = 2 det N`, so both
eigenvalues of `NN†` equal `det N` (the characteristic polynomial is `(λ - det N)²`). -/
theorem fixes_one (N : M2 K) (h : N.a + N.b = N.c + N.d) (l : K) :
    l ^ 2 - tr (N * dag N) * l + det (N * dag N) = (l - det N) ^ 2 := by
  have h' : N.a = N.c + N.d - N.b := by linear_combination h
  simp [tr, det, h']; ring

/-- For the five classical operators the maps fix `1`, and `det M(t)` is
`t, t, 4t, 4t(1-t), t(1-t)` (`𝒞, 𝒜, 𝒥, H₀, ℋ`); so `λ(t)` is as stated after Proposition 10.4 (`prop:hardy-I`). -/
theorem classical_lambda (t : K) :
    ((M_C t).a + (M_C t).b = (M_C t).c + (M_C t).d ∧ det (M_C t) = t) ∧
    ((M_A t).a + (M_A t).b = (M_A t).c + (M_A t).d ∧ det (M_A t) = t) ∧
    ((M_J t).a + (M_J t).b = (M_J t).c + (M_J t).d ∧ det (M_J t) = 4 * t) ∧
    ((M_H0 t).a + (M_H0 t).b = (M_H0 t).c + (M_H0 t).d ∧ det (M_H0 t) = 4 * t * (1 - t)) ∧
    ((M_H t).a + (M_H t).b = (M_H t).c + (M_H t).d ∧ det (M_H t) = t * (1 - t)) := by
  simp only [M_C, M_A, M_J, M_H0, M_H, det]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring

/-- After Proposition 10.4 (`prop:hardy-I`): `M_𝒞(t)† = M_𝒜(t)`, and `M(t)† = M(1-t)` for `H₀` and `ℋ`. -/
theorem classical_dag (t : K) :
    dag (M_C t) = M_A t ∧ dag (M_H0 t) = M_H0 (1 - t) ∧ dag (M_H t) = M_H (1 - t) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [M_C, M_A, M_H0, M_H] <;> ring

/-- Proof of Corollary 10.2 (`cor:norm`): `R = [[1,-p],[-p,1]]` satisfies `R R† = (1-p²) I`, `γ_R(p) = 0`
and the bottom row of `R` vanishes at `q = 1/p`. -/
theorem R_matrix (p : K) (hp : p ≠ 0) :
    (⟨1, -p, -p, 1⟩ : M2 K) * dag ⟨1, -p, -p, 1⟩ = (1 - p ^ 2) • (one : M2 K) ∧
      num (⟨1, -p, -p, 1⟩ : M2 K) p = 0 ∧ den (⟨1, -p, -p, 1⟩ : M2 K) (1 / p) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp <;> ring
  · simp [num]
  · simp [den]; field_simp; ring

/-- The matrices `X` of the classical semigroups (end of Section 10 (`sec:hardy`)): `X_𝒞 = -Ṁ_𝒞`,
`X_𝒜 = X_𝒞†`, `X_𝒥 = ½(Σ - I)` (from the normalized matrix `M_𝒥(t)/(-2)`),
`X_{H₀} = 2Σ`. -/
def X_C : M2 K := ⟨-1, 0, -1, 0⟩
def X_A : M2 K := ⟨-1, 1, 0, 0⟩
def X_J : M2 K := (1 / 2 : K) • (sig + (-1 : K) • one)
def X_H0 : M2 K := (2 : K) • sig

theorem classical_X [CharZero K] (t : K) :
    M_C t = one + (t - 1) • (-1 : K) • X_C ∧
    X_A = dag (X_C : M2 K) ∧
    (-1 / 2 : K) • M_J t = one + (t - 1) • (-1 : K) • X_J ∧
    M_H0 t = one + (t - 1 / 2) • X_H0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [M_C, M_J, M_H0, X_C, X_A, X_J, X_H0] <;> ring

/-- The values `Q_X(1)` and `Q_X(-1)`: `(0,-2)`, `(0,-2)`, `(0,0)`, `(0,0)`; so
condition (26) (`eq:inward`), `Q_X(1) ≥ 0 ≥ Q_X(-1)`, holds in each case. -/
theorem classical_inward [CharZero K] :
    (Q (X_C : M2 K) 1 = 0 ∧ Q (X_C : M2 K) (-1) = -2) ∧
    (Q (X_A : M2 K) 1 = 0 ∧ Q (X_A : M2 K) (-1) = -2) ∧
    (Q (X_J : M2 K) 1 = 0 ∧ Q (X_J : M2 K) (-1) = 0) ∧
    (Q (X_H0 : M2 K) 1 = 0 ∧ Q (X_H0 : M2 K) (-1) = 0) := by
  simp only [Q, X_C, X_A, X_J, X_H0, smul_a, smul_b, smul_c, smul_d, add_a, add_b, add_c,
    add_d, sig_a, sig_b, sig_c, sig_d, one_a, one_b, one_c, one_d]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring

/-! ## Corollary 10.5 (`cor:exact-norms`): the matrix computations in its proof

What is checked: the reduction of the point `-1` to the point `1`, the matrices `S` of the
automorphisms `φ` and `SS† = (1-w₀²)I`, the determinants `det M(t)` of the three cases, the
eigenfunctions `(1-z)^α` of `ℛ_u`, the value `2/(1+√λ₁)`, and the identities behind the test
functions `u_ε` for `𝒥`. Not checked: the integrals, the limits, and the operator theory. -/

section ExactNorms

/-- `det(κN) = κ² det N`: the bound `(1/|g|)∫₀¹ dt/√det M(t)` does not change if `M(t)` is
multiplied by `κ` and `g` is divided by `κ` (proof of Corollary 10.5 (`cor:exact-norms`)). -/
theorem det_smul (k : K) (N : M2 K) : det (k • N) = k ^ 2 * det N := by
  simp [det]; ring

/-- Proof of Corollary 10.5 (`cor:exact-norms`): with `Π = [[1,0],[0,-1]]`,
`γ_{ΠNΠ}(z) = -γ_N(-z)` and `(ΠNΠ)(ΠNΠ)† = Π(NN†)Π`; so the point `-1` reduces to the point `1`. -/
theorem R_reflect (N : M2 K) (z : K) :
    mob ((⟨1, 0, 0, -1⟩ : M2 K) * N * ⟨1, 0, 0, -1⟩) z = -mob N (-z) ∧
    ((⟨1, 0, 0, -1⟩ : M2 K) * N * ⟨1, 0, 0, -1⟩) * dag ((⟨1, 0, 0, -1⟩ : M2 K) * N * ⟨1, 0, 0, -1⟩) =
      (⟨1, 0, 0, -1⟩ : M2 K) * (N * dag N) * ⟨1, 0, 0, -1⟩ := by
  constructor
  · simp only [mob, mul_a, mul_b, mul_c, mul_d]
    rw [← neg_div]; congr 1 <;> ring
  · ext <;> simp <;> ring

/-- Proof of Corollary 10.5 (`cor:exact-norms`), directly: when `γ_N` fixes `-1`
(`a + c = b + d`), `tr(NN†) = 2 det N`, so both eigenvalues of `NN†` equal `det N`. -/
theorem fixes_neg_one (N : M2 K) (h : N.a + N.c = N.b + N.d) (l : K) :
    l ^ 2 - tr (N * dag N) * l + det (N * dag N) = (l - det N) ^ 2 := by
  have h' : N.a = N.b + N.d - N.c := by linear_combination h
  simp [tr, det, h']; ring

/-- Proof of Corollary 10.5(ii) (`cor:exact-norms`): `S = [[s, -s w₀], [-w₀, 1]]`, `s = ±1`, is
the matrix of `φ(w) = ±(w-w₀)/(1-w₀w)`, and `SS† = (1-w₀²)I`; so `(1-w₀²)^{1/2} Λ_φ` is unitary
by Corollary 10.2 (`cor:norm`). The maps in the proof of Corollary 9.15
(`cor:covariance-classes`) have this form: `-w` (`s = -1`, `w₀ = 0`), `(w-a)/(1-aw)` (`s = 1`,
`w₀ = a`), and `(r₂w-1)/(r₂-w)`, whose matrix is `r₂` times that with `s = 1`, `w₀ = 1/r₂`. -/
theorem exact_S (s w0 w : K) (hs : s ^ 2 = 1) :
    (⟨s, -(s * w0), -w0, 1⟩ : M2 K) * dag ⟨s, -(s * w0), -w0, 1⟩ = (1 - w0 ^ 2) • (one : M2 K) ∧
    mob (⟨s, -(s * w0), -w0, 1⟩ : M2 K) w = s * ((w - w0) / (1 - w0 * w)) := by
  constructor
  · ext <;> simp
    · linear_combination (1 - w0 ^ 2) * hs
    · ring
    · ring
  · simp only [mob]; rw [mul_div_assoc']; congr 1 <;> ring

/-- Proof of Corollary 9.15 (`cor:covariance-classes`) and of Corollary 10.5(ii)
(`cor:exact-norms`): the matrices of `-w`, `(w-a)/(1-aw)` and `(r₂w-1)/(r₂-w)` are of the form
`[[s, -s w₀], [-w₀, 1]]` of `exact_S`, the last one up to the factor `r₂`. -/
theorem exact_S_cases (a r : K) (hr : r ≠ 0) :
    (⟨-1, 0, 0, 1⟩ : M2 K) = ⟨-1, -((-1) * 0), -0, 1⟩ ∧
    (⟨1, -a, -a, 1⟩ : M2 K) = ⟨1, -(1 * a), -a, 1⟩ ∧
    (⟨r, -1, -1, r⟩ : M2 K) = r • (⟨1, -(1 * (1 / r)), -(1 / r), 1⟩ : M2 K) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp <;> field_simp

/-- Proof of Corollary 10.5 (`cor:exact-norms`): with `g = 1` and `D_t` as the bottom row,
`det M(t)` is `4t(1-t)(1-b²)` for `𝒫_b` (with the matrix of `Pb_matrix`), `(r₂-a)²t` for
`𝒪_{a,r₂}` (Eq. (23) (`eq:O-matrix`)) and `λ₁ + (1-λ₁)t` for `ℛ_u` (Theorem 9.10 (`thm:branch3`)). -/
theorem exact_dets [CharZero K] (b a r p l t : K) (har : a - r ≠ 0) :
    det ((-2 : K) • (((1 - t) * (1 - b)) • Ep (-1) 1 + (t * (1 + b)) • Ep 1 (-1))) =
      4 * t * (1 - t) * (1 - b ^ 2) ∧
    det ((r - a) • (Ep a r + t • Ep r a)) = (r - a) ^ 2 * t ∧
    det (EpInf p + (l + t * (1 - l)) • EInf p) = l + t * (1 - l) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [det, Ep]; ring
  · obtain ⟨e, he, hr⟩ : ∃ e, e ≠ 0 ∧ r = a - e := ⟨a - r, har, by ring⟩
    subst hr
    simp [det, Ep]; field_simp; ring
  · simp [det, EpInf, EInf]

/-- Proof of Corollary 10.5(iii) (`cor:exact-norms`): for `ℛ_u` with fixed point `p`, the maps of
Theorem 9.10 (`thm:branch3`) satisfy `p - γ_t(z) = a₁(t)(p - z)`; for `p = 1` this gives
`f_α ∘ γ_t = a₁(t)^α f_α` for `f_α(z) = (1-z)^α`, since `a₁(t) > 0`. -/
theorem exact_Ru_eigen (p l t z : K) :
    p - mob (EpInf p + (l + t * (1 - l)) • EInf p) z = (l + t * (1 - l)) * (p - z) := by
  rw [(Ru_maps p l t z).2.1]; ring

/-- Proof of Corollary 10.5(iii) (`cor:exact-norms`): the eigenvalue
`(1-λ₁^{α+1})/((1-λ₁)(α+1))` at `α = -1/2` is `2/(1+√λ₁)`; with `s = √λ₁`,
`(1-s)/((1-s²)/2) = 2/(1+s)`. (The integral `∫₀¹ a₁(t)^α dt` itself is not formalized.) -/
theorem exact_Ru_value [CharZero K] (s : K) (h1 : 1 - s ≠ 0) (h2 : 1 + s ≠ 0) :
    (1 - s) / ((1 - s ^ 2) * (1 / 2)) = 2 / (1 + s) := by
  have h3 : 1 - s ^ 2 ≠ 0 := by
    rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]; exact mul_ne_zero h1 h2
  field_simp; ring

/-- Proof of Corollary 10.5(ii) (`cor:exact-norms`): if `(1-z²)u' = (1-2ε)zu` (true for
`u_ε = (1-z²)^{ε-1/2}`), then `(1+z)u - (1-z²)u' = (1+2εz)u`; so `-u_ε` satisfies Eq. (25)
(`eq:J-ode`) with right side `(1+2εz)u_ε`. -/
theorem exact_J_test (ε z u u' : K) (h : (1 - z ^ 2) * u' = (1 - 2 * ε) * z * u) :
    (1 + z) * u - (1 - z ^ 2) * u' = (1 + 2 * ε * z) * u ∧
    (1 + z) * (-u) - (1 - z ^ 2) * (-u') = -((1 + 2 * ε * z) * u) := by
  exact ⟨by linear_combination (-1 : K) * h, by linear_combination h⟩

/-- Proof of Corollary 10.5(ii) (`cor:exact-norms`): `h = 1/(1-z)`, with `h' = 1/(1-z)²`, solves
the homogeneous equation `(1+z)h - (1-z²)h' = 0` of Eq. (25) (`eq:J-ode`). -/
theorem exact_J_homogeneous (z : K) (hz : 1 - z ≠ 0) :
    (1 + z) * (1 / (1 - z)) - (1 - z ^ 2) * (1 / (1 - z) ^ 2) = 0 := by
  field_simp; ring

end ExactNorms

end Semigroup.PartIII
