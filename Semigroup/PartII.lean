/-
Copyright (c) 2026 Epameinondas A. Diamantopoulos.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Semigroup.PartI

/-!
# Part II (Sections 6–9): the operators of semigroup type

The three cases of the maps, the kernel equations, the classification of the operators of
semigroup type, the common formula, the three families, and the Möbius covariance of the
family `𝒪_{a,r₂}`.
Analytic steps (integrals, derivatives of `log`, exponentials) are not formalized;
where a step needs `exp` or `sech`, we check the algebra after naming
`y = e^{r}`, `x = e^{r-θ}`, `e = e^{θ}` and stating their relations as hypotheses.
-/

namespace Semigroup.PartII

open Semigroup Semigroup.M2 Semigroup.PartI

variable {K : Type*} [Field K]

/-! ## Section 7 (`sec:classification`): equations for the kernel (Lemma 7.1 (`lem:kernel-equations`)) -/

section KernelEquations

variable (u v Dh0 Dh1 t g ζ : K)

/-- `N̂_t = (1-t) u D̂₀ + t v D̂₁`. -/
def Nh : K := (1 - t) * u * Dh0 + t * v * Dh1
/-- `D̂_t = (1-t) D̂₀ + t D̂₁`. -/
def Dh : K := (1 - t) * Dh0 + t * Dh1

/-- Proof of Lemma 7.1 (`lem:kernel-equations`): `(γ_t - u)/(v - γ_t) = t D̂₁/((1-t) D̂₀)`, cross-multiplied. -/
theorem ratio_hat :
    (Nh u v Dh0 Dh1 t - u * Dh Dh0 Dh1 t) * ((1 - t) * Dh0) =
      t * Dh1 * (v * Dh Dh0 Dh1 t - Nh u v Dh0 Dh1 t) := by
  simp only [Nh, Dh]; ring

/-- Eq. (22) (`eq:kernel-interp`) at `ζ = u` and `ζ = v` gives `g D̂₁ (v-u)` and `g D̂₀ (v-u)`,
i.e. `K_u = g D̂₁`, `K_v = g D̂₀` (Eq. (21) (`eq:kernel-equations`)). -/
theorem interp_endpoints :
    g * (Dh1 * (v - u) + Dh0 * (u - u)) = g * Dh1 * (v - u) ∧
      g * (Dh1 * (v - v) + Dh0 * (v - u)) = g * Dh0 * (v - u) := by
  constructor <;> ring

/-- `D_t = g D̂_t` and `N_t = g N̂_t` when `K_v = g D̂₀`, `K_u = g D̂₁`. -/
theorem D_N_factor :
    (1 - t) * (g * Dh0) + t * (g * Dh1) = g * Dh Dh0 Dh1 t ∧
      (1 - t) * (g * Dh0) * u + t * (g * Dh1) * v = g * Nh u v Dh0 Dh1 t := by
  constructor <;> simp only [Nh, Dh] <;> ring

end KernelEquations

/-! ## Section 6 (`sec:configurations`): the three cases (Theorem 6.1 (`thm:configurations`)) and the matrices `M̂(t)` (Eq. (20) (`eq:Dhat`))

For each case, with the endpoints of the case and the bottom row `D̂_t` of
Eq. (20) (`eq:Dhat`), we check: `D̂_t` interpolates `D̂₀, D̂₁`; and the map `γ_t = N̂_t/D̂_t`
has the stated normal form, in cross-multiplied form. -/

section Cases

variable (p q d κ m0 t z : K)

/-- Case (I): `u ≡ p`, `v ≡ q`, `D̂_t = d(1-t)(z-q) - t(z-p)`,
and `W(γ_t) = m(t) W(z)` with `m(t) = t/(d(1-t))`, `W(z) = (z-p)/(z-q)`. -/
theorem caseI :
    Dh (d * (z - q)) (-(z - p)) t = d * (1 - t) * (z - q) - t * (z - p) ∧
    (Nh p q (d * (z - q)) (-(z - p)) t - p * Dh (d * (z - q)) (-(z - p)) t) *
        (d * (1 - t) * (z - q)) =
      t * (z - p) * (Nh p q (d * (z - q)) (-(z - p)) t - q * Dh (d * (z - q)) (-(z - p)) t) := by
  constructor <;> simp only [Nh, Dh] <;> ring

/-- Case (II), two fixed points: `u ≡ p`, `v = id`, `D̂_t = (d + (1-d)t)(z-q) - t(z-p)`,
`m(t) = t/(d + (1-d)t)`. -/
theorem caseII_two :
    Dh (d * (z - q)) (p - q) t = (d + (1 - d) * t) * (z - q) - t * (z - p) ∧
    (Nh p z (d * (z - q)) (p - q) t - p * Dh (d * (z - q)) (p - q) t) *
        ((z - q) * (d + (1 - d) * t)) =
      t * (z - p) * (Nh p z (d * (z - q)) (p - q) t - q * Dh (d * (z - q)) (p - q) t) := by
  constructor <;> simp only [Nh, Dh] <;> ring

/-- Case (II), one fixed point: `D̂_t = t + κ(1-t)(z-p)`, and
`1/(γ_t - p) = 1/(z-p) + c(t)` with `c(t) = κ(1-t)/t`, cross-multiplied:
`γ_t - p = t(z-p)/D̂_t`. -/
theorem caseII_one :
    Dh (κ * (z - p)) 1 t = t + κ * (1 - t) * (z - p) ∧
    Nh p z (κ * (z - p)) 1 t - p * Dh (κ * (z - p)) 1 t = t * (z - p) := by
  constructor <;> simp only [Nh, Dh] <;> ring

/-- Case (III): `u(z) = p + m₀(z-p)`, `v = id`, `D̂_t = d + (1-d)t`, and
`γ_t - p = m(t)(z-p)` with `m(t) = (m₀d + (1-m₀d)t)/(d + (1-d)t)`, cross-multiplied. -/
theorem caseIII :
    Dh d 1 t = d + (1 - d) * t ∧
    Nh (p + m0 * (z - p)) z d 1 t - p * Dh d 1 t = (m0 * d + (1 - m0 * d) * t) * (z - p) := by
  constructor <;> simp only [Nh, Dh] <;> ring

/-- `m(τ) = 1` for `d = τ/(1-τ)` in case (I); `m(1) = 1` in cases (II), (III);
`m(0) = m₀` in case (III). -/
theorem m_values (τ : K) (h0 : τ ≠ 0) (h1 : 1 - τ ≠ 0) (hd : d ≠ 0) :
    τ / (τ / (1 - τ) * (1 - τ)) = 1 ∧ (1 : K) / (d + (1 - d) * 1) = 1 ∧
      (m0 * d + (1 - m0 * d) * 0) / (d + (1 - d) * 0) = m0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ h1, div_self h0]
  · rw [mul_one, show d + (1 - d) = (1 : K) by ring, div_one]
  · rw [mul_zero, add_zero, mul_zero, add_zero, mul_div_assoc, div_self hd, mul_one]

end Cases

/-! ## Section 7 (`sec:classification`): the classification (Theorem 7.2 (`thm:main-classification`)) -/

section Classification

variable (p q g d m0 ζ z α β : K)

/-- Case (I) of Theorem 7.2 (`thm:main-classification`): Eq. (22) (`eq:kernel-interp`) reads `(q-p)K = g[d(ζ-p)(z-q) + (ζ-q)(z-p)]`, which is
Eq. (23) (`eq:branch1-solution`) with `β = g/(q-p)`, `α = dβ`. -/
theorem classI_kernel (h : q - p ≠ 0) :
    let β := g / (q - p); let α := d * β
    (q - p) * (α * (ζ - p) * (z - q) + β * (ζ - q) * (z - p)) =
      g * (d * (ζ - p) * (z - q) + (ζ - q) * (z - p)) := by
  intro β α
  simp only [α, β]
  rw [show (q - p) * (d * (g / (q - p)) * (ζ - p) * (z - q) + g / (q - p) * (ζ - q) * (z - p))
      = (q - p) * (g / (q - p)) * (d * (ζ - p) * (z - q) + (ζ - q) * (z - p)) by ring,
    mul_div_cancel₀ _ h]

/-- Case (I): the kernel `α(ζ-p)(z-q) + β(ζ-q)(z-p)` is `A(ζ)z + B(ζ)` with
`A(ζ) = α(ζ-p) + β(ζ-q)`, and `K(p,p) = K(q,q) = 0`. -/
theorem classI_A :
    α * (ζ - p) * (z - q) + β * (ζ - q) * (z - p) =
      (α * (ζ - p) + β * (ζ - q)) * z + (-(α * q * (ζ - p)) - β * p * (ζ - q)) ∧
    α * (p - p) * (p - q) + β * (p - q) * (p - p) = 0 ∧
    α * (q - p) * (q - q) + β * (q - q) * (q - p) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Case (I): `g = β(q-p)`, `d = α/β` and `τ = d/(1+d) = α/(α+β)`. -/
theorem classI_tau (hβ : β ≠ 0) :
    (α / β) / (1 + α / β) = α / (α + β) := by
  rw [one_add_div hβ, div_div_div_cancel_right₀ hβ, add_comm]

/-- Case (I): the zero of `A` lies strictly between `p` and `q` when `αβ > 0`. -/
theorem classI_zero_between {L : Type*} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    (p q α β : L) (hpq : p < q) (hab : 0 < α * β) :
    p < (α * p + β * q) / (α + β) ∧ (α * p + β * q) / (α + β) < q := by
  rcases lt_or_gt_of_ne (show α ≠ 0 by rintro rfl; simp at hab) with hα | hα
  · have hβ : β < 0 := by
      by_contra h; replace h := not_lt.mp h; nlinarith [mul_nonpos_of_nonpos_of_nonneg hα.le h]
    have hs : α + β < 0 := by linarith
    constructor
    · rw [← neg_div_neg_eq, lt_div_iff₀ (by linarith)]; nlinarith
    · rw [← neg_div_neg_eq, div_lt_iff₀ (by linarith)]; nlinarith
  · have hβ : 0 < β := by
      by_contra h; replace h := not_lt.mp h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hα.le h]
    have hs : 0 < α + β := by linarith
    constructor
    · rw [lt_div_iff₀ hs]; nlinarith
    · rw [div_lt_iff₀ hs]; nlinarith

/-- Case (II) of Theorem 7.2 (`thm:main-classification`): the right side of Eq. (22) (`eq:kernel-interp`) is
`g[(p-q)(z-ζ) + d(z-q)(ζ-p)]`; at `z = p` it is `g(d-1)(p-q)(ζ-p)`, and for `d = 1`
it equals `g(z-p)(ζ-q)`, so `K(ζ,z) = g(ζ-q)`. -/
theorem classII :
    g * ((p - q) * (p - ζ) + d * (p - q) * (ζ - p)) = g * (d - 1) * (p - q) * (ζ - p) ∧
    g * ((p - q) * (z - ζ) + 1 * (z - q) * (ζ - p)) = g * (z - p) * (ζ - q) := by
  constructor <;> ring

/-- Case (II): vanishing at `z = p` for every `ζ` forces `d = 1`. -/
theorem classII_d (hg : g ≠ 0) (hpq : p - q ≠ 0)
    (h : ∀ ζ : K, g * (d - 1) * (p - q) * (ζ - p) = 0) : d = 1 := by
  have h1 := h (p + 1)
  rw [show p + 1 - p = (1 : K) by ring, mul_one] at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hg
    · linear_combination h3
  · exact absurd h2 hpq

/-- Case (II), one fixed point: at `z = p` the right side is `g(p-ζ) ≢ 0`, so this case
does not occur. -/
theorem classII_one (κ : K) :
    g * ((p - ζ) + κ * (p - p) * (ζ - p)) = g * (p - ζ) := by ring

/-- Case (III): the right side `g[(z-ζ) + d(ζ - u(z))]`, with `u(z) = p + m₀(z-p)`,
is `g(1-d)(p-ζ)` at `z = p`, and `g(1-m₀)(z-p)` for `d = 1`, so `K ≡ g`. -/
theorem classIII :
    g * ((p - ζ) + d * (ζ - (p + m0 * (p - p)))) = g * (1 - d) * (p - ζ) ∧
    g * ((z - ζ) + 1 * (ζ - (p + m0 * (z - p)))) = g * (1 - m0) * (z - p) := by
  constructor <;> ring

end Classification

/-! ## Section 8 (`sec:lift`): a common formula (Theorem 8.1 (`thm:unified`)) -/

section Common

variable (p q : K) (hpq : p - q ≠ 0)
include hpq

/-- Proof device: write `q = p - e` with `e ≠ 0`. -/
local macro "reparam'" : tactic => `(tactic|
  (obtain ⟨e, he, hq⟩ : ∃ e, e ≠ 0 ∧ q = p - e := ⟨p - q, hpq, by ring⟩; subst hq))

/-- `Φ_r = e^{r/2} E_p + e^{-r/2} E_q`, written with `y = e^{r/2}`. -/
def Φ (y : K) : M2 K := y • Ep p q + y⁻¹ • Ep q p

/-- `Φ_r Φ_s = Φ_{r+s}`. -/
theorem Φ_mul (y y' : K) : Φ p q y * Φ p q y' = Φ p q (y * y') := by
  simp only [Φ]; rw [spectral_mul p q hpq, mul_inv]

/-- `det Φ_r = 1`. -/
theorem det_Φ (y : K) (hy : y ≠ 0) : det (Φ p q y) = 1 := by
  reparam'
  simp [Φ, det, Ep]
  ring_nf; field_simp

/-- Proof of Theorem 8.1 (`thm:unified`): the weight of `Λ_{Φ_r}` is
`e^{-r/2}(p-q)/((z-q) - e^{-r}(z-p))`; we check `(p-q) · den Φ_r(z) = y(z-q) - y⁻¹(z-p)`. -/
theorem den_Φ (y z : K) :
    (p - q) * den (Φ p q y) z = y * (z - q) - y⁻¹ * (z - p) := by
  reparam'
  simp [Φ, den, Ep]
  ring_nf; field_simp; ring

/-- Proof of Theorem 8.1 (`thm:unified`): `M̂(t) = (p-q)[d(1-t)E_p + tE_q]` in case (I) and
`(p-q)[E_p + tE_q]` in case (II) (with `d = 1`): their rows are `N̂_t`, `D̂_t`. -/
theorem Mhat_I (d t z : K) :
    num ((p - q) • ((d * (1 - t)) • Ep p q + t • Ep q p)) z =
        Nh p q (d * (z - q)) (-(z - p)) t ∧
      den ((p - q) • ((d * (1 - t)) • Ep p q + t • Ep q p)) z =
        Dh (d * (z - q)) (-(z - p)) t := by
  reparam'
  constructor <;> simp [num, den, Ep, Nh, Dh] <;> ring_nf <;> field_simp <;> ring

theorem Mhat_II (t z : K) :
    num ((p - q) • (Ep p q + t • Ep q p)) z = Nh p z (1 * (z - q)) (p - q) t ∧
      den ((p - q) • (Ep p q + t • Ep q p)) z = Dh (1 * (z - q)) (p - q) t := by
  reparam'
  constructor <;> simp [num, den, Ep, Nh, Dh] <;> ring_nf <;> field_simp <;> ring

end Common

/-- Case (III): `M̂(t) = E_p + (m₀ + (1-m₀)t) E_∞` (with `d = 1`). -/
theorem Mhat_III (p m0 t z : K) :
    num (EpInf p + (m0 + (1 - m0) * t) • EInf p) z = Nh (p + m0 * (z - p)) z 1 1 t ∧
      den (EpInf p + (m0 + (1 - m0) * t) • EInf p) z = Dh 1 1 t := by
  constructor <;> simp [num, den, EpInf, EInf, Nh, Dh]; ring

/-! ## Section 9.2 (`sec:branch1`): the family `𝒫_b` -/

section Pb

variable [CharZero K] (b ζ z t : K)

/-- Proposition 9.1 (`prop:branch1-wellposed`): with `α + β = 1`, `b = β - α`, the kernel
`α(ζ+1)(z-1) + β(ζ-1)(z+1)` is `(ζ-b)(z+b) - (1-b²)`, i.e. `A₁ = 1`, `A₂ = -b`, `B₁ = b`,
`B₂ = -1`; and `τ = α = (1-b)/2`. -/
theorem Pb_kernel :
    (1 - b) / 2 * (ζ + 1) * (z - 1) + (1 + b) / 2 * (ζ - 1) * (z + 1) =
      (ζ - b) * (z + b) - (1 - b ^ 2) ∧
    (ζ - b) * (z + b) - (1 - b ^ 2) = Ker 1 (-b) b (-1) ζ z :=
  ⟨by ring, by simp only [Ker]; ring⟩

omit [CharZero K] in
/-- Proof of Theorem 9.2 (`thm:branch1-family`): `K_u = -(1+b)(z+1)`, `K_v = (1-b)(z-1)`, and the eigenvalues
`D_t(-1) = -2(1-t)(1-b)`, `D_t(1) = -2t(1+b)`. -/
theorem Pb_KuKv :
    Ker 1 (-b) b (-1) (-1) z = -(1 + b) * (z + 1) ∧ Ker 1 (-b) b (-1) 1 z = (1 - b) * (z - 1) ∧
    Dt 1 (-b) b (-1) (-1) 1 (-1) t = -2 * (1 - t) * (1 - b) ∧
    Dt 1 (-b) b (-1) (-1) 1 1 t = -2 * t * (1 + b) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Ker, Dt] <;> ring

/-- Proof of Theorem 9.2 (`thm:branch1-family`): `M_b(t) = -2[(1-t)(1-b)E_{-1} + t(1+b)E_1]`, with
`E_{-1} = ½(I - Σ)`, `E_1 = ½(I + Σ)`: its rows are `N_t`, `D_t`. -/
theorem Pb_matrix :
    Ep (-1 : K) 1 = (1 / 2 : K) • (one + (-1 : K) • sig) ∧
    Ep (1 : K) (-1) = (1 / 2 : K) • (one + sig) ∧
    num ((-2 : K) • (((1 - t) * (1 - b)) • Ep (-1) 1 + (t * (1 + b)) • Ep 1 (-1))) z =
      Nt 1 (-b) b (-1) (-1) 1 z t ∧
    den ((-2 : K) • (((1 - t) * (1 - b)) • Ep (-1) 1 + (t * (1 + b)) • Ep 1 (-1))) z =
      Dt 1 (-b) b (-1) (-1) 1 z t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp [Ep] <;> ring
  · ext <;> simp [Ep] <;> ring
  · simp [num, Ep, Nt, Ker]; ring
  · simp [den, Ep, Dt, Ker]; ring

/-- Proof of Theorem 9.2 (`thm:branch1-family`), the change of parameter `t/(1-t) = e^{2(r-θ_b)}`. With
`x = e^{r-θ_b}`, `y = e^r = x e`, `e = e^{θ_b}`, `S = √(1-b²)`, so that `S e = 1+b` and
`S = (1-b)e`: `t = x²/(1+x²)`, `sech(r-θ_b) = 2x/(1+x²)`, and the eigenvalues
`-2t(1+b)`, `-2(1-t)(1-b)` of `M_b(t)` are `-S sech(r-θ_b)` times `e^{r}`, `e^{-r}`;
also `4t(1-t) = sech²(r-θ_b)`. -/
theorem Pb_reparam (x e S : K) (hx : x ≠ 0) (he : e ≠ 0) (h1 : 1 + x ^ 2 ≠ 0)
    (hSe : S * e = 1 + b) (hS : S = (1 - b) * e) :
    -2 * (x ^ 2 / (1 + x ^ 2)) * (1 + b) = -S * (2 * x / (1 + x ^ 2)) * (x * e) ∧
    -2 * (1 - x ^ 2 / (1 + x ^ 2)) * (1 - b) = -S * (2 * x / (1 + x ^ 2)) * (x * e)⁻¹ ∧
    4 * (x ^ 2 / (1 + x ^ 2)) * (1 - x ^ 2 / (1 + x ^ 2)) = (2 * x / (1 + x ^ 2)) ^ 2 := by
  generalize hw : 1 + x ^ 2 = w at *
  refine ⟨?_, ?_, ?_⟩
  · rw [← hSe]; field_simp
  · rw [hS]; field_simp; rw [← hw]; ring
  · field_simp; rw [← hw]; ring

omit [CharZero K] in
/-- Proposition 9.3 (`prop:branch1-nonresolvent`) (no resolvent formula): with `w = z+b`, `u = 𝒫_b1 = L/(2w)`,
`u' = L'/(2w) - L/(2w²)` and `L'(1-z²) = -2`, we have
`2w²[(μ-Γ)u] = 2w + ((μ+b)z + μb + 1) L`, where `Γu = (1-z²)u' - zu`. Stated without
division: the hypotheses are `2wu = L`, `2w²u' = L'w - L`, `L'(1-z²) = -2`. -/
theorem Pb_nonresolvent (μ u u' L L' : K)
    (hu : 2 * (z + b) * u = L) (hu' : 2 * (z + b) ^ 2 * u' = L' * (z + b) - L)
    (hL : L' * (1 - z ^ 2) = -2) :
    2 * (z + b) ^ 2 * (μ * u - ((1 - z ^ 2) * u' - z * u)) =
      2 * (z + b) + ((μ + b) * z + μ * b + 1) * L := by
  linear_combination (μ * (z + b) + z * (z + b)) * hu - (1 - z ^ 2) * hu' - (z + b) * hL

omit [CharZero K] in
/-- The coefficient `(μ+b)z + μb + 1` of `L_b` vanishes identically only if `1 - b² = 0`. -/
theorem Pb_coeff (μ : K) (h1 : μ + b = 0) (h2 : μ * b + 1 = 0) : 1 - b ^ 2 = 0 := by
  linear_combination h2 - b * h1

end Pb

/-! ## Section 9.3 (`sec:canonical`): the family `𝒪_{a,r₂}` -/

section Oar

variable (a r2 z t : K)

/-- Proof of Theorem 9.5 (`thm:canonical-family`): for the kernel `r₂ - ζ` (`A = 0`, `B(ζ) = r₂ - ζ`) with `u ≡ a`,
`v = id`: `D_t = (1-t)(r₂-z) + t(r₂-a)`, with eigenvalues `D_t(a) = r₂-a`,
`D_t(r₂) = t(r₂-a)`, and the matrix is `(r₂-a)(E_a + tE_{r₂})` (Eq. (24) (`eq:O-matrix`)). -/
theorem O_matrix (h : a - r2 ≠ 0) :
    Dt 0 0 (-1) r2 a z z t = (1 - t) * (r2 - z) + t * (r2 - a) ∧
    Dt 0 0 (-1) r2 a a a t = r2 - a ∧ Dt 0 0 (-1) r2 a r2 r2 t = t * (r2 - a) ∧
    num ((r2 - a) • (Ep a r2 + t • Ep r2 a)) z = Nt 0 0 (-1) r2 a z z t ∧
    den ((r2 - a) • (Ep a r2 + t • Ep r2 a)) z = Dt 0 0 (-1) r2 a z z t := by
  obtain ⟨e, he, hr⟩ : ∃ e, e ≠ 0 ∧ r2 = a - e := ⟨a - r2, h, by ring⟩
  subst hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Dt, Ker]; ring
  · simp only [Dt, Ker]; ring
  · simp only [Dt, Ker]; ring
  · simp [num, Ep, Nt, Ker]; ring_nf; field_simp; ring
  · simp [den, Ep, Dt, Ker]; ring_nf; field_simp; ring

/-- Theorem 9.5 (`thm:canonical-family`): the generator. With `X = -E_{r₂}`, Lemma 2.1(ii) (`lem:Lambda`) gives
`Γf = Q_{E_{r₂}} f' + (bottom row of E_{r₂}) f`; here `Q_{E_{r₂}} = (z-a)(z-r₂)/(r₂-a)`
and the bottom row is `(z-a)/(r₂-a)`. -/
theorem O_generator (h : r2 - a ≠ 0) :
    Q (Ep r2 a) z * (r2 - a) = (z - a) * (z - r2) ∧ den (Ep r2 a) z * (r2 - a) = z - a := by
  constructor <;> simp [Q, den, Ep] <;> field_simp <;> ring

/-- Corollary 9.8 (`cor:specializations`) (classical operators): `G_{0,1} = z(z-1)`, `h_{0,1} = z` (Cesàro) and
`G_{1,-1} = (1-z²)/2`, `h_{1,-1} = (1-z)/2` (`𝒥`). -/
theorem O_classical [CharZero K] :
    Q (Ep (1 : K) 0) z * (1 - 0) = z * (z - 1) ∧ den (Ep (1 : K) 0) z * (1 - 0) = z ∧
    Q (Ep (-1 : K) 1) z * (-1 - 1) = (z - 1) * (z + 1) ∧
      den (Ep (-1 : K) 1) z * (-1 - 1) = z - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Q, den, Ep] <;> ring

/-- Corollary 9.8 (`cor:specializations`): the differential equations of `𝒞` and `𝒥` follow from
`(z-a)u' + u = f/(r₂-z)` (Eq. (25) (`eq:general-ode`) of Corollary 9.7 (`cor:general-ode`)), here multiplied by `r₂ - z`. -/
theorem O_odes (u u' f : K) :
    (((z - 0) * u' + u) * (1 - z) = f → z * (z - 1) * u' + (z - 1) * u = -f) ∧
    (((z - 1) * u' + u) * (-1 - z) = f → (1 + z) * u - (1 - z ^ 2) * u' = -f) := by
  constructor <;> intro h <;> linear_combination -h

end Oar

/-! ## Section 9.4 (`sec:branch3`): the family `ℛ_u` -/

/-- Proof of Proposition 9.11 (`prop:branch3-factorization`): if `ℛ_u = c(μ - Γ₀)⁻¹`, comparing on `e₀, e₁, e₂` gives `c = μ`,
`(1+λ₁)(μ+1) = 2μ` and `(1+λ₁+λ₁²)(μ+2) = 3μ`; these force `λ₁(1-λ₁)² = 0`. -/
theorem Ru_resolvent (l μ : K) (h1 : (1 + l) * (μ + 1) = 2 * μ)
    (h2 : (1 + l + l ^ 2) * (μ + 2) = 3 * μ) : l * (1 - l) ^ 2 = 0 := by
  linear_combination (l - 1) * h2 - (l ^ 2 + l - 2) * h1

theorem Ru_resolvent' (l μ : K) (hl : l ≠ 1) (h1 : (1 + l) * (μ + 1) = 2 * μ)
    (h2 : (1 + l + l ^ 2) * (μ + 2) = 3 * μ) : l = 0 := by
  have h := Ru_resolvent l μ h1 h2
  rcases mul_eq_zero.mp h with h' | h'
  · exact h'
  · exact absurd (by linear_combination -(pow_eq_zero_iff (n := 2) (by norm_num)).mp h') hl

/-- Proof of Proposition 9.11 (`prop:branch3-factorization`): the values `ℛ_u e_n = (1-λ^{n+1})/((1-λ)(n+1)) e_n` for `n = 0, 1, 2`. -/
theorem Ru_values (l : K) (hl : 1 - l ≠ 0) :
    (1 - l ^ 1) / (1 - l) = 1 ∧ (1 - l ^ 2) / (1 - l) = 1 + l ∧
      (1 - l ^ 3) / (1 - l) = 1 + l + l ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [div_eq_iff hl] <;> ring

/-- Theorem 9.10 (`thm:branch3`): for `u(z) = x₁ + λ₁z` with `x₁ = (1-λ₁)p`, the maps
`γ_t = (1-t)u + t·id` are `γ_t(z) = p + a₁(t)(z-p)`, `a₁(t) = λ₁ + t(1-λ₁)`; their matrix is
`E_p + a₁(t)E_∞`, with determinant `a₁(t)`. -/
theorem Ru_maps (p l t z : K) :
    (1 - t) * ((1 - l) * p + l * z) + t * z = p + (l + t * (1 - l)) * (z - p) ∧
    mob (EpInf p + (l + t * (1 - l)) • EInf p) z = p + (l + t * (1 - l)) * (z - p) ∧
    det (EpInf p + (l + t * (1 - l)) • EInf p) = l + t * (1 - l) := by
  refine ⟨by ring, ?_, ?_⟩
  · simp [mob, EpInf, EInf]; ring
  · simp [det, EpInf, EInf]

/-! ## Section 9.6 (`sec:covariance`): the operators `𝒪_{a,r₂}` up to Möbius changes of variable

The proof of Lemma 9.14 (`lem:covariance`) rests on one matrix identity: the matrix `S` of `φ`
carries the projections of the pair `(a, r₂)` to those of the pair `(φ(a), φ(r₂))`. To treat
finite points and `∞` alike, we work with vectors of `K²`: the vector of `p ∈ K` is `(p, 1)`,
that of `∞` is `(1, 0)`, and `E(v, w)` is the projection onto the line of `v` along the line
of `w`, that is, `E(v, w) x = (det(x, w)/det(v, w)) v`. -/

section Covariance

/-- The action of a matrix on a vector of `K²`. -/
def mulVec (N : M2 K) (x : K × K) : K × K := (N.a * x.1 + N.b * x.2, N.c * x.1 + N.d * x.2)

/-- `det(v, w) = v₁w₂ - v₂w₁`. -/
def det2 (v w : K × K) : K := v.1 * w.2 - v.2 * w.1

/-- The projection onto the line of `v` along the line of `w`. -/
def Eproj (v w : K × K) : M2 K :=
  (1 / det2 v w) • (⟨v.1 * w.2, -(v.1 * w.1), v.2 * w.2, -(v.2 * w.1)⟩ : M2 K)

/-- Section 4 (`sec:orbits`): `E(v, w)` is the projection `E_p` of the pair `(p, q)`, of the
pair `(p, ∞)`, and `E_∞` of the pair `(p, ∞)`, for the vectors of these points. -/
theorem Eproj_eq (p q : K) :
    Eproj (p, 1) (q, 1) = Ep p q ∧ Eproj (p, 1) (1, 0) = EpInf p ∧
      Eproj (1, 0) (p, 1) = EInf p := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [Eproj, det2, Ep, EpInf, EInf]

/-- `E(v, w)` depends only on the lines of `v` and `w`. -/
theorem Eproj_smul (μ ν v1 v2 w1 w2 : K) (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (hvw : det2 (v1, v2) (w1, w2) ≠ 0) :
    Eproj (μ * v1, μ * v2) (ν * w1, ν * w2) = Eproj (v1, v2) (w1, w2) := by
  have h : det2 (μ * v1, μ * v2) (ν * w1, ν * w2) = μ * ν * det2 (v1, v2) (w1, w2) := by
    simp only [det2]; ring
  simp only [Eproj, h]
  generalize det2 (v1, v2) (w1, w2) = D at hvw ⊢
  ext <;> simp <;> field_simp

/-- `det(Sv, Sw) = det S · det(v, w)`. -/
theorem det2_mulVec (S : M2 K) (v w : K × K) :
    det2 (mulVec S v) (mulVec S w) = det S * det2 v w := by
  simp only [det2, mulVec, det]; ring

/-- **Proof of Lemma 9.14** (`lem:covariance`): for invertible `S`, `E(Sv, Sw) S = S E(v, w)`;
so `E'_{a'} S = S E_a` and `E'_{r'} S = S E_{r₂}` when `S` maps the vectors of `a` and `r₂` to
multiples of the vectors of `a' = φ(a)` and `r' = φ(r₂)` (finite or not). -/
theorem Eproj_conj (S : M2 K) (v w : K × K) (hS : det S ≠ 0) (hvw : det2 v w ≠ 0) :
    Eproj (mulVec S v) (mulVec S w) * S = S * Eproj v w := by
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  simp only [Eproj, det2_mulVec]
  simp only [det2] at hvw ⊢
  simp only [det] at hS ⊢
  ext <;> simp [mulVec] <;> field_simp <;> ring

/-- `(A + tB)S = AS + t(BS)` and `S(A + tB) = SA + t(SB)`. -/
theorem add_smul_mul (A B S : M2 K) (t : K) :
    (A + t • B) * S = A * S + t • (B * S) ∧ S * (A + t • B) = S * A + t • (S * B) := by
  constructor <;> ext <;> simp <;> ring

/-- Lemma 9.14 (`lem:covariance`), the matrices: `(E'_{a'} + tE'_{r'})S = S(E_a + tE_{r₂})`,
where `E_a + tE_{r₂}` is the matrix of `Ô_{a,r₂}` in Eq. (24) (`eq:O-matrix`). -/
theorem covariance_matrix (S : M2 K) (v w : K × K) (t : K) (hS : det S ≠ 0)
    (hvw : det2 v w ≠ 0) :
    (Eproj (mulVec S v) (mulVec S w) + t • Eproj (mulVec S w) (mulVec S v)) * S =
      S * (Eproj v w + t • Eproj w v) := by
  have hwv : det2 w v ≠ 0 := by
    intro h; apply hvw; simp only [det2] at h ⊢; linear_combination -h
  rw [(add_smul_mul _ _ _ t).1, (add_smul_mul _ _ _ t).2, Eproj_conj S v w hS hvw,
    Eproj_conj S w v hS hwv]

/-- **Lemma 9.14** (`lem:covariance`), the operators: by Lemma 2.1(i) (`lem:Lambda`),
`Λ_S(Λ_{E'_{a'} + tE'_{r'}} f) = Λ_{E_a + tE_{r₂}}(Λ_S f)`; integrating over `t` gives
`Λ_φ(Ô_{φ(a),φ(r₂)} f) = Ô_{a,r₂}(Λ_φ f)`. -/
theorem covariance_Lambda (S : M2 K) (v w : K × K) (t : K) (hS : det S ≠ 0)
    (hvw : det2 v w ≠ 0) (f : K → K) (z : K) (h1 : den S z ≠ 0)
    (h2 : den (Eproj v w + t • Eproj w v) z ≠ 0) :
    Λ S (Λ (Eproj (mulVec S v) (mulVec S w) + t • Eproj (mulVec S w) (mulVec S v)) f) z =
      Λ (Eproj v w + t • Eproj w v) (Λ S f) z := by
  rw [Λ_comp _ _ f z h1, Λ_comp _ _ f z h2, covariance_matrix S v w t hS hvw]

/-- Proof of Lemma 9.14 (`lem:covariance`): `S` maps the vector of `p` to `(num S p, den S p)`,
which is `den S p` times the vector of `γ_S(p)` if `den S p ≠ 0`, and `num S p` times the vector
of `∞` if `den S p = 0`; and it maps the vector of `∞` to `(a, c)`. -/
theorem mulVec_vec (S : M2 K) (p : K) :
    mulVec S (p, 1) = (num S p, den S p) ∧
    (den S p ≠ 0 → mulVec S (p, 1) = (den S p * mob S p, den S p * 1)) ∧
    (den S p = 0 → mulVec S (p, 1) = (num S p * 1, num S p * 0)) ∧
    mulVec S (1, 0) = (S.a, S.c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mulVec, num, den]
  · intro h
    simp only [den] at h
    refine Prod.ext ?_ ?_
    · simp only [mulVec, mob, den, mul_one]
      generalize S.c * p + S.d = D at h ⊢
      field_simp
    · simp [mulVec, den]
  · intro h
    simp only [den] at h
    refine Prod.ext ?_ ?_
    · simp [mulVec, num]
    · simp [mulVec, h]
  · simp [mulVec]

/-- `γ_S(a) - γ_S(r) = det S (a - r)/((ca+d)(cr+d))`. -/
theorem mob_sub (S : M2 K) (a r : K) (ha : den S a ≠ 0) (hr : den S r ≠ 0) :
    mob S a - mob S r = det S * (a - r) / (den S a * den S r) := by
  simp only [mob, den, det] at *
  rw [div_sub_div _ _ ha hr]; congr 1; ring

/-- Lemma 9.14 (`lem:covariance`) when `a`, `r₂`, `φ(a)` and `φ(r₂)` are finite:
`(E_{φ(a)} + tE_{φ(r₂)}) S = S (E_a + tE_{r₂})`. -/
theorem covariance_finite (S : M2 K) (a r t : K) (hS : det S ≠ 0) (har : a - r ≠ 0)
    (ha : den S a ≠ 0) (hr : den S r ≠ 0) :
    (Ep (mob S a) (mob S r) + t • Ep (mob S r) (mob S a)) * S = S * (Ep a r + t • Ep r a) := by
  have hvw : det2 ((a, 1) : K × K) (r, 1) ≠ 0 := by simpa [det2] using har
  have h' : det2 ((mob S a, 1) : K × K) (mob S r, 1) ≠ 0 := by
    simp only [det2, mul_one, one_mul]
    rw [mob_sub S a r ha hr]
    exact div_ne_zero (mul_ne_zero hS har) (mul_ne_zero ha hr)
  have h'' : det2 ((mob S r, 1) : K × K) (mob S a, 1) ≠ 0 := by
    intro h; apply h'; simp only [det2] at h ⊢; linear_combination -h
  have key := covariance_matrix S (a, 1) (r, 1) t hS hvw
  rw [(mulVec_vec S a).2.1 ha, (mulVec_vec S r).2.1 hr,
    Eproj_smul _ _ _ _ _ _ ha hr h', Eproj_smul _ _ _ _ _ _ hr ha h''] at key
  rw [← (Eproj_eq (mob S a) (mob S r)).1, ← (Eproj_eq (mob S r) (mob S a)).1,
    ← (Eproj_eq a r).1, ← (Eproj_eq r a).1]
  exact key

/-- Lemma 9.14 (`lem:covariance`) when `φ(r₂) = ∞`, as for `φ(w) = (r₂w-1)/(r₂-w)` in the proof
of Corollary 9.15 (`cor:covariance-classes`): `(E_{φ(a)} + tE_∞) S = S (E_a + tE_{r₂})`, with the
projections of the pair `(φ(a), ∞)`. -/
theorem covariance_to_inf (S : M2 K) (a r t : K) (hS : det S ≠ 0) (har : a - r ≠ 0)
    (ha : den S a ≠ 0) (hr : den S r = 0) :
    (EpInf (mob S a) + t • EInf (mob S a)) * S = S * (Ep a r + t • Ep r a) := by
  have hvw : det2 ((a, 1) : K × K) (r, 1) ≠ 0 := by simpa [det2] using har
  have hn : num S r ≠ 0 := by
    intro hn0; apply hS; simp only [num, den, det] at hn0 hr ⊢
    linear_combination S.a * hr - S.c * hn0
  have key := covariance_matrix S (a, 1) (r, 1) t hS hvw
  have h1 : det2 ((mob S a, 1) : K × K) (1, 0) ≠ 0 := by simp [det2]
  have h2 : det2 ((1, 0) : K × K) (mob S a, 1) ≠ 0 := by simp [det2]
  rw [(mulVec_vec S a).2.1 ha, (mulVec_vec S r).2.2.1 hr,
    Eproj_smul _ _ _ _ _ _ ha hn h1, Eproj_smul _ _ _ _ _ _ hn ha h2] at key
  rw [← (Eproj_eq (mob S a) 0).2.1, ← (Eproj_eq (mob S a) 0).2.2,
    ← (Eproj_eq a r).1, ← (Eproj_eq r a).1]
  exact key

/-- **Corollary 9.15** (`cor:covariance-classes`), the representatives: `E_0 + tE_1 = M_𝒞(t)`,
`E_1 + tE_∞ = M_𝒜(t)` and `-2(E_1 + tE_{-1}) = M_𝒥(t)`; so, by Eq. (24) (`eq:O-matrix`) and
`Λ_{κN} = κ⁻¹Λ_N`, `Ô_{0,1} = 𝒞`, `Ô_{1,∞} = 𝒜` and `Ô_{1,-1} = -2𝒥`. -/
theorem classes_representatives [CharZero K] (t : K) :
    Ep (0 : K) 1 + t • Ep 1 0 = M_C t ∧ EpInf (1 : K) + t • EInf 1 = M_A t ∧
      (-2 : K) • (Ep (1 : K) (-1) + t • Ep (-1) 1) = M_J t := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [Ep, EpInf, EInf, M_C, M_A, M_J] <;> ring

/-- Proof of Corollary 9.15 (`cor:covariance-classes`): `φ(w) = -w` changes the signs of `a` and
`r₂`; `φ(w) = (w-a)/(1-aw)` sends `a` to `0` and fixes `1` and `-1`; and
`φ(w) = (r₂w-1)/(r₂-w)` fixes `1` and sends `r₂` to `∞`. -/
theorem classes_maps (a r w : K) (ha : 1 - a ^ 2 ≠ 0) (hr : r ^ 2 - 1 ≠ 0) :
    mob (⟨-1, 0, 0, 1⟩ : M2 K) w = -w ∧
    mob (⟨1, -a, -a, 1⟩ : M2 K) a = 0 ∧ mob (⟨1, -a, -a, 1⟩ : M2 K) 1 = 1 ∧
    mob (⟨1, -a, -a, 1⟩ : M2 K) (-1) = -1 ∧
    mob (⟨r, -1, -1, r⟩ : M2 K) 1 = 1 ∧ den (⟨r, -1, -1, r⟩ : M2 K) r = 0 ∧
    num (⟨r, -1, -1, r⟩ : M2 K) r ≠ 0 := by
  have ha1 : 1 - a ≠ 0 := fun h => ha (by linear_combination (1 + a) * h)
  have ha2 : -a + 1 ≠ 0 := fun h => ha1 (by linear_combination h)
  have ha3 : a + 1 ≠ 0 := fun h => ha (by linear_combination (1 - a) * h)
  have hr1 : -1 + r ≠ 0 := fun h => hr (by linear_combination (r + 1) * h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mob]
  · simp [mob]
  · simp only [mob]; rw [div_eq_one_iff_eq (by simpa using ha2)]; ring
  · simp only [mob]; rw [div_eq_iff (by intro h; apply ha3; linear_combination h)]; ring
  · simp only [mob]; rw [div_eq_one_iff_eq (by simpa using hr1)]; ring
  · simp [den]
  · simp only [num]; intro h; apply hr; linear_combination h

/-- Proof of Corollary 9.15 (`cor:covariance-classes`) and of Corollary 10.5 (`cor:exact-norms`):
for `w = x + iy` and real `w₀`, `|w-w₀|² - |1-w₀w|² = (1-w₀²)(|w|²-1)`. So, for `-1 < w₀ < 1`, the
map `φ(w) = ±(w-w₀)/(1-w₀w)` maps the disc, the circle and the exterior onto themselves; on the
real line it preserves `(-1,1)`, `{-1,1}` and `ℝ̂ \ [-1,1]`. -/
theorem disc_identity (w0 x y : K) :
    ((x - w0) ^ 2 + y ^ 2) - ((1 - w0 * x) ^ 2 + (w0 * y) ^ 2) =
      (1 - w0 ^ 2) * ((x ^ 2 + y ^ 2) - 1) := by ring

end Covariance

end Semigroup.PartII
