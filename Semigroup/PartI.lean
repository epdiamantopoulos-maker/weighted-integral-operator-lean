/-
Copyright (c) 2026 Epameinondas A. Diamantopoulos.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Semigroup.Common

/-!
# Part I (Sections 2–5): the maps and the operators as a semigroup

Each declaration names, in its docstring, the place in the paper whose computation it
checks, by number and by LaTeX label; `scripts/sync_numbers.py` keeps the numbers in step
with the compiled paper. Analytic steps (integrals, limits, boundedness on `H²`, matrix
exponentials) are *not* formalized; only the algebraic identities on which they rest.
-/

namespace Semigroup.PartI

open Semigroup Semigroup.M2

variable {K : Type*} [Field K]

/-! ## Section 2 (`sec:identity`): Möbius maps and matrices -/

/-- Clearing an inner denominator in a Möbius expression (helper). -/
theorem frac_lin (A B C E n D : K) (hD : D ≠ 0) :
    (A * (n / D) + B) / (C * (n / D) + E) = (A * n + B * D) / (C * n + E * D) := by
  rw [mul_div_assoc', mul_div_assoc', div_add' _ _ _ hD, div_add' _ _ _ hD,
    div_div_div_cancel_right₀ hD]

/-- `γ_{MN} = γ_M ∘ γ_N` wherever `cz + d ≠ 0` (Section 2 (`sec:identity`), cf. Beardon). -/
theorem mob_mul (M N : M2 K) (z : K) (hN : den N z ≠ 0) :
    mob (M * N) z = mob M (mob N z) := by
  simp only [mob, den, mul_a, mul_b, mul_c, mul_d] at *
  rw [frac_lin _ _ _ _ _ _ hN]
  congr 1 <;> ring

/-- Cocycle: the denominator of `MN` at `z` is `den M (γ_N z) · den N z`
(proof of Lemma 2.1(i) (`lem:Lambda`)). -/
theorem den_mul (M N : M2 K) (z : K) (hN : den N z ≠ 0) :
    den (M * N) z = den M (mob N z) * den N z := by
  simp only [den, mob, mul_c, mul_d] at *
  have hx : (N.a * z + N.b) / (N.c * z + N.d) * (N.c * z + N.d) = N.a * z + N.b :=
    div_mul_cancel₀ _ hN
  linear_combination (-M.c) * hx

/-- Eq. (5) (`eq:mobius-fixed`): `γ_N(z) = z - Q_N(z)/(cz+d)`. -/
theorem mob_eq_sub_Q (N : M2 K) (z : K) (h : den N z ≠ 0) :
    mob N z = z - Q N z / den N z := by
  simp only [mob, Q, den] at *
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff h]
  ring

/-- `Q_N(ζ) = ζ(cζ+d) - (aζ+b)`, so `Q_N(ζ) = 0` iff `(ζ,1)` is an eigenvector of `N`
with eigenvalue `cζ+d`. -/
theorem Q_eq (N : M2 K) (ζ : K) : Q N ζ = ζ * den N ζ - num N ζ := by
  simp only [Q, den, num]; ring

theorem eigvec_iff (N : M2 K) (ζ : K) :
    Q N ζ = 0 ↔ num N ζ = den N ζ * ζ := by
  rw [Q_eq]; constructor <;> intro h <;> linear_combination -h

/-- `Q_N` is linear in `N`, and `Q_I = 0`. -/
theorem Q_add (M N : M2 K) (z : K) : Q (M + N) z = Q M z + Q N z := by
  simp only [Q, add_a, add_b, add_c, add_d]; ring

theorem Q_smul (k : K) (N : M2 K) (z : K) : Q (k • N) z = k * Q N z := by
  simp only [Q, smul_a, smul_b, smul_c, smul_d]; ring

theorem Q_one (z : K) : Q (one : M2 K) z = 0 := by simp [Q]

/-- `Q_N ≡ 0` exactly when `N` is a multiple of `I` (coefficient comparison). -/
theorem Q_zero_iff (N : M2 K) :
    (N.c = 0 ∧ N.d - N.a = 0 ∧ N.b = 0) ↔ ∃ k : K, N = k • (one : M2 K) := by
  constructor
  · rintro ⟨hc, hda, hb⟩
    refine ⟨N.a, ?_⟩
    ext <;> simp [hc, hb]; linear_combination hda
  · rintro ⟨k, rfl⟩; simp

/-- `ζ² Q_N(1/ζ) = c + (d-a)ζ - bζ²` (the zero at `∞`). -/
theorem Q_at_infty (N : M2 K) (ζ : K) (hζ : ζ ≠ 0) :
    ζ ^ 2 * Q N (1 / ζ) = N.c + (N.d - N.a) * ζ - N.b * ζ ^ 2 := by
  simp only [Q]; field_simp

/-- `Λ_{κN} = κ⁻¹ Λ_N` (Section 2 (`sec:identity`)). -/
theorem Λ_smul (κ : K) (hκ : κ ≠ 0) (N : M2 K) (f : K → K) (z : K) :
    Λ (κ • N) f z = κ⁻¹ * Λ N f z := by
  have hm : mob (κ • N) z = mob N z := by
    simp only [mob, smul_a, smul_b, smul_c, smul_d]
    rw [show κ * N.a * z + κ * N.b = κ * (N.a * z + N.b) by ring,
        show κ * N.c * z + κ * N.d = κ * (N.c * z + N.d) by ring,
        mul_div_mul_left _ _ hκ]
  have hd : den (κ • N) z = κ * den N z := by simp only [den, smul_c, smul_d]; ring
  simp only [Λ, hm, hd]
  generalize f (mob N z) = F
  generalize den N z = D
  rw [div_mul_eq_div_div_swap, div_eq_inv_mul]

/-- **Lemma 2.1(i)** (`lem:Lambda`): `Λ_N(Λ_M f) = Λ_{MN} f`. -/
theorem Λ_comp (M N : M2 K) (f : K → K) (z : K) (hN : den N z ≠ 0) :
    Λ N (Λ M f) z = Λ (M * N) f z := by
  simp only [Λ]
  rw [mob_mul M N z hN, den_mul M N z hN, div_div]

/-- `I + rX`, written out. -/
theorem one_add_smul (X : M2 K) (r : K) :
    one + r • X = (⟨1 + r * X.a, r * X.b, r * X.c, 1 + r * X.d⟩ : M2 K) := by
  ext <;> simp

/-- **Lemma 2.1(ii)** (`lem:Lambda`), first-order part: for `N(r) = I + rX` (which agrees with `e^{rX}`
to first order), `(γ_{N(r)}(z) - z)/r = -Q_X(z)/(1 + r(x₂₁z + x₂₂))`; letting `r → 0`
gives `∂_r γ_{e^{rX}}(z)|_{r=0} = -Q_X(z)`. Likewise the denominator is
`1 + r(x₂₁ z + x₂₂)`, whose derivative is `x₂₁ z + x₂₂`. -/
theorem first_order (X : M2 K) (r z : K) (hr : r ≠ 0)
    (h : 1 + r * (X.c * z + X.d) ≠ 0) :
    (mob (one + r • X) z - z) / r = -Q X z / (1 + r * (X.c * z + X.d)) := by
  rw [one_add_smul]
  simp only [mob, Q]
  rw [show r * X.c * z + (1 + r * X.d) = 1 + r * (X.c * z + X.d) by ring]
  generalize hE : 1 + r * (X.c * z + X.d) = E at *
  rw [div_eq_div_iff hr h, div_sub' h, div_mul_eq_mul_div, div_eq_iff h]
  rw [← hE]; ring

/-! ### Maps that are Möbius in a parameter (Eq. (6) (`eq:detP`)) -/

/-- The matrix `P(z)` with `D₀, D₁` and endpoints `u, v` (values at a fixed `z`). -/
def Pmat (u v D0 D1 : K) : M2 K := ⟨v * D1 - u * D0, u * D0, D1 - D0, D0⟩

/-- `det P(z) = (v(z) - u(z)) D₀(z) D₁(z)`. -/
theorem det_P (u v D0 D1 : K) : det (Pmat u v D0 D1) = (v - u) * D0 * D1 := by
  simp only [det, Pmat]; ring

/-- `γ_t(z) = γ_{P(z)}(t)` interpolates: it equals `u` at `t = 0` and `v` at `t = 1`. -/
theorem P_endpoints (u v D0 D1 : K) (h0 : D0 ≠ 0) (h1 : D1 ≠ 0) :
    mob (Pmat u v D0 D1) 0 = u ∧ mob (Pmat u v D0 D1) 1 = v := by
  simp only [mob, Pmat]
  constructor
  · rw [div_eq_iff (by simpa using h0)]; ring
  · rw [div_eq_iff (by simpa using h1)]; ring

/-! ## Section 3 (`sec:prelim`): the change of variable -/

section ChangeOfVariable

variable (A1 A2 B1 B2 : K)

/-- The kernel `K(ζ,z) = A(ζ) z + B(ζ)`. -/
def Ker (ζ z : K) : K := (A1 * ζ + A2) * z + (B1 * ζ + B2)

variable (u v z t : K)

/-- `D_t = (1-t) K_v + t K_u`, with `K_u = K(u,z)`, `K_v = K(v,z)`. -/
def Dt : K := (1 - t) * Ker A1 A2 B1 B2 v z + t * Ker A1 A2 B1 B2 u z

/-- `N_t = (1-t) K_v u + t K_u v`. -/
def Nt : K := (1 - t) * Ker A1 A2 B1 B2 v z * u + t * Ker A1 A2 B1 B2 u z * v

/-- **Key identity of Section 3** (`sec:prelim`): `D_t(z) K(γ_t(z), z) = K_u(z) K_v(z)` for every `t`;
this is what makes the weight equal to `1/D_t` (condition (C3)). -/
theorem Dt_mul_Ker (h : Dt A1 A2 B1 B2 u v z t ≠ 0) :
    Dt A1 A2 B1 B2 u v z t *
        Ker A1 A2 B1 B2 (Nt A1 A2 B1 B2 u v z t / Dt A1 A2 B1 B2 u v z t) z =
      Ker A1 A2 B1 B2 u z * Ker A1 A2 B1 B2 v z := by
  have key : ∀ n d : K, d ≠ 0 →
      d * Ker A1 A2 B1 B2 (n / d) z = (A1 * n + A2 * d) * z + (B1 * n + B2 * d) := by
    intro n d hd; simp only [Ker]; field_simp
  rw [key _ _ h]
  simp only [Nt, Dt, Ker]
  ring

/-- `det P(z) = (v-u) K_u K_v` once `D₀ = K_v`, `D₁ = K_u`. -/
theorem det_P_kernel :
    det (Pmat u v (Ker A1 A2 B1 B2 v z) (Ker A1 A2 B1 B2 u z)) =
      (v - u) * Ker A1 A2 B1 B2 u z * Ker A1 A2 B1 B2 v z := by
  rw [det_P]; ring

/-- Eq. (11) (`eq:ratio`): `γ_t - u = t K_u (v-u)/D_t` and `v - γ_t = (1-t) K_v (v-u)/D_t`. -/
theorem gamma_sub_u (h : Dt A1 A2 B1 B2 u v z t ≠ 0) :
    Nt A1 A2 B1 B2 u v z t / Dt A1 A2 B1 B2 u v z t - u =
      t * Ker A1 A2 B1 B2 u z * (v - u) / Dt A1 A2 B1 B2 u v z t := by
  rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
  simp only [Nt, Dt]; ring

theorem v_sub_gamma (h : Dt A1 A2 B1 B2 u v z t ≠ 0) :
    v - Nt A1 A2 B1 B2 u v z t / Dt A1 A2 B1 B2 u v z t =
      (1 - t) * Ker A1 A2 B1 B2 v z * (v - u) / Dt A1 A2 B1 B2 u v z t := by
  rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
  simp only [Nt, Dt]; ring

/-- `(1-t) v + t u = r_z(1-t)`: the zeros of `D_t` correspond to zeros of `K` on the segment. -/
theorem Dt_eq_Ker : Dt A1 A2 B1 B2 u v z t = Ker A1 A2 B1 B2 ((1 - t) * v + t * u) z := by
  simp only [Dt, Ker]; ring

/-- The only possible zero of `K(·,z)` is `γ_∞(z) = -(A₂z+B₂)/(A₁z+B₁)`. -/
theorem Ker_zero (ζ : K) (h : A1 * z + B1 ≠ 0) :
    Ker A1 A2 B1 B2 ζ z = 0 ↔ ζ = -(A2 * z + B2) / (A1 * z + B1) := by
  simp only [Ker]
  rw [eq_div_iff h]
  constructor <;> intro h' <;> linear_combination h'

end ChangeOfVariable

/-! ### Table 1 (`tab:examples`): the five classical operators

For each operator we check, with `g = 1`, that the numerator `N_t` and denominator
`D_t` of Section 3 (`sec:prelim`) (computed from `(A₁,A₂,B₁,B₂)` and the endpoints) are the top and
bottom rows of the matrix `M(t)` of the table, and the value of `τ`. -/

section Table

variable (z t : K)

/-- Cesàro: `(0,0,-1,1)`, `u ≡ 0`, `v = id`, `M(t) = [[t,0],[t-1,1]]`. -/
def M_C : M2 K := ⟨t, 0, t - 1, 1⟩
theorem table_C :
    Nt 0 0 (-1) 1 0 z z t = num (M_C t) z ∧ Dt 0 0 (-1) 1 0 z z t = den (M_C t) z := by
  constructor <;> simp only [Nt, Dt, Ker, num, den, M_C] <;> ring

/-- Adjoint `𝒜`: `(0,0,0,1)`, `u ≡ 1`, `v = id`, `M(t) = [[t,1-t],[0,1]]`. -/
def M_A : M2 K := ⟨t, 1 - t, 0, 1⟩
theorem table_A :
    Nt 0 0 0 1 1 z z t = num (M_A t) z ∧ Dt 0 0 0 1 1 z z t = den (M_A t) z := by
  constructor <;> simp only [Nt, Dt, Ker, num, den, M_A] <;> ring

/-- `𝒥`: `(0,0,-1,-1)`, `u ≡ 1`, `v = id`, `M(t) = [[-(t+1),t-1],[t-1,-(t+1)]]`. -/
def M_J : M2 K := ⟨-(t + 1), t - 1, t - 1, -(t + 1)⟩
theorem table_J :
    Nt 0 0 (-1) (-1) 1 z z t = num (M_J t) z ∧ Dt 0 0 (-1) (-1) 1 z z t = den (M_J t) z := by
  constructor <;> simp only [Nt, Dt, Ker, num, den, M_J] <;> ring

/-- Reduced Hilbert `H₀`: `(-1,0,0,1)`, `u ≡ -1`, `v ≡ 1`, `M(t) = [[1,2t-1],[2t-1,1]]`. -/
def M_H0 : M2 K := ⟨1, 2 * t - 1, 2 * t - 1, 1⟩
theorem table_H0 :
    Nt (-1) 0 0 1 (-1) 1 z t = num (M_H0 t) z ∧ Dt (-1) 0 0 1 (-1) 1 z t = den (M_H0 t) z := by
  constructor <;> simp only [Nt, Dt, Ker, num, den, M_H0] <;> ring

/-- Hilbert matrix `ℋ`: `(-1,0,0,1)`, `u ≡ 0`, `v ≡ 1`, `M(t) = [[0,t],[t-1,1]]`. -/
def M_H : M2 K := ⟨0, t, t - 1, 1⟩
theorem table_H :
    Nt (-1) 0 0 1 0 1 z t = num (M_H t) z ∧ Dt (-1) 0 0 1 0 1 z t = den (M_H t) z := by
  constructor <;> simp only [Nt, Dt, Ker, num, den, M_H] <;> ring

/-- The values of `τ`: `M(τ)` is a multiple of `I` (`M_J(1) = -2I`). -/
theorem table_tau [CharZero K] :
    M_C (1 : K) = one ∧ M_A (1 : K) = one ∧ M_J (1 : K) = (-2 : K) • one ∧
      M_H0 (1 / 2 : K) = one := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [M_C, M_A, M_J, M_H0] <;> ring

/-- **Corollary 4.3** (`cor:hilbert`): no `M_ℋ(τ)` is a multiple of `I`. -/
theorem hilbert_no_identity (τ k : K) : M_H τ ≠ k • (one : M2 K) := by
  intro h
  have ha : (0 : K) = k * 1 := congrArg M2.a h
  have hd : (1 : K) = k * 1 := congrArg M2.d h
  exact one_ne_zero (hd.trans ha.symm)

/-- The example after Theorem 5.1 (`thm:lift`): the kernel `(2-z)(1-ζ)` with the Cesàro endpoints
has `K_u = 2-z`, `K_v = (2-z)(1-z)` and the same ratio `t K_u/((1-t)K_v)` as `𝒞`. -/
theorem example_g (h : (2 - z) ≠ 0) :
    t * (2 - z) / ((1 - t) * ((2 - z) * (1 - z))) = t * 1 / ((1 - t) * (1 - z)) := by
  rw [mul_one, show (1 - t) * ((2 - z) * (1 - z)) = (2 - z) * ((1 - t) * (1 - z)) by ring,
    show t * (2 - z) = (2 - z) * t by ring, mul_div_mul_left _ _ h]

/-- The example after Proposition 4.4 (`prop:extent`): `K ≡ 1`, `u(z) = -z/2`, `v = id` gives
`γ_t(z) = (3t-1)z/2`, with `det M(t) = (3t-1)/2`. -/
theorem example_dilation [CharZero K] :
    Nt 0 0 0 1 (-z / 2) z z t = (3 * t - 1) * z / 2 ∧ Dt 0 0 0 1 (-z / 2) z z t = 1 := by
  constructor <;> simp only [Nt, Dt, Ker] <;> ring

end Table

/-! ## Section 4 (`sec:orbits`): the maps as a semigroup (proof of Theorem 4.2 (`thm:reparam`)) -/

section Normalized

variable (X : M2 K) (δ : K)

/-- `Q_{M(t)} = δ Q` for `M(t) = I + δ Ṁ`. -/
theorem Q_normalized (z : K) : Q (one + δ • X) z = δ * Q X z := by
  rw [Q_add, Q_smul, Q_one, zero_add]

/-- Cayley–Hamilton: `X² = (tr X) X - (det X) I`. -/
theorem cayley_hamilton : X * X = tr X • X + (-det X) • (one : M2 K) := by
  ext <;> simp [tr, det] <;> ring

/-- `e^{rṀ} = ν I + ξ Ṁ` is the multiple `ν M(τ + ξ/ν)` of `M`. -/
theorem exp_as_M (ν ξ : K) (hν : ν ≠ 0) :
    ν • (one : M2 K) + ξ • X = ν • (one + (ξ / ν) • X) := by
  ext <;> simp <;> field_simp

/-- `det M(t) = 1 + δ tr Ṁ + δ² det Ṁ`. -/
theorem det_normalized : det (one + δ • X) = 1 + δ * tr X + δ ^ 2 * det X := by
  simp [det, tr]; ring

/-- **Eq. (17)** (`eq:M-ode`), proof of Proposition 4.4 (`prop:extent`): `(Ṁ + δ det Ṁ · I) M(t) = det M(t) · Ṁ`. -/
theorem M_ode : (X + (δ * det X) • (one : M2 K)) * (one + δ • X) = det (one + δ • X) • X := by
  ext <;> simp [det] <;> ring

end Normalized

/-! ### Projections and normal forms -/

section Projections

variable (p q : K) (hpq : p - q ≠ 0)
include hpq

/-- Proof device: write `q = p - e` with `e ≠ 0`. -/
macro "reparam" : tactic => `(tactic|
  (obtain ⟨e, he, hq⟩ : ∃ e, e ≠ 0 ∧ q = p - e := ⟨p - q, hpq, by ring⟩; subst hq))

theorem Ep_add_Eq : Ep p q + Ep q p = (one : M2 K) := by
  reparam
  ext <;> simp [Ep] <;> ring_nf <;> field_simp

theorem Ep_mul_Eq : Ep p q * Ep q p = (0 : K) • (one : M2 K) := by
  reparam
  ext <;> simp [Ep] <;> ring_nf

theorem Ep_idem : Ep p q * Ep p q = Ep p q := by
  reparam
  ext <;> simp [Ep] <;> ring_nf <;> field_simp <;> ring

/-- `E_p` fixes the vector of `p` and annihilates the vector of `q`. -/
theorem Ep_vectors :
    num (Ep p q) p = p ∧ den (Ep p q) p = 1 ∧ num (Ep p q) q = 0 ∧ den (Ep p q) q = 0 := by
  reparam
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Ep, num, den] <;> ring_nf <;> field_simp

/-- Coordinatewise product of `λ_p E_p + λ_q E_q`. -/
theorem spectral_mul (l1 l2 m1 m2 : K) :
    (l1 • Ep p q + l2 • Ep q p) * (m1 • Ep p q + m2 • Ep q p) =
      (l1 * m1) • Ep p q + (l2 * m2) • Ep q p := by
  reparam
  ext <;> simp [Ep] <;> ring_nf <;> field_simp <;> ring

/-- **(N1)**: for `N = λ_p E_p + λ_q E_q`, the numerator of `γ_N(z) - p` is `λ_q (z-p)`
and that of `γ_N(z) - q` is `λ_p (z-q)`, over the common denominator `cz+d`. -/
theorem N1 (lp lq z : K) :
    num (lp • Ep p q + lq • Ep q p) z - p * den (lp • Ep p q + lq • Ep q p) z = lq * (z - p) ∧
    num (lp • Ep p q + lq • Ep q p) z - q * den (lp • Ep p q + lq • Ep q p) z = lp * (z - q) := by
  reparam
  constructor <;> simp [Ep, num, den] <;> ring_nf <;> field_simp; ring

end Projections

/-- **(N1)** with `q = ∞`: `N(z,1) = λ_p (p,1) + λ_∞ (z-p)(1,0)`. -/
theorem N1_infty (p lp lq z : K) :
    num (lp • EpInf p + lq • EInf p) z = lp * p + lq * (z - p) ∧
      den (lp • EpInf p + lq • EInf p) z = lp := by
  constructor <;> simp [EpInf, EInf, num, den]; ring

/-- **(N2)**: if `Q_N(z) = c(z-p)²`, i.e. `a = d + 2cp`, `b = -cp²`, then
`γ_N(z) - p = λ_p (z-p)/(λ_p + c(z-p))` with `λ_p = cp + d`. -/
theorem N2 (N : M2 K) (p z : K) (ha : N.a = N.d + 2 * N.c * p) (hb : N.b = -(N.c * p ^ 2)) :
    num N z - p * den N z = (N.c * p + N.d) * (z - p) ∧
      den N z = (N.c * p + N.d) + N.c * (z - p) := by
  constructor <;> simp only [num, den, ha, hb] <;> ring

/-- Lemma 4.5 (`lem:orbit-structure`), eigenvalues of `M(t) = I + δṀ`: if `(ζ,1)` is an eigenvector of `Ṁ` with
eigenvalue `μ`, it is one of `M(t)` with eigenvalue `1 + δμ`. -/
theorem eig_normalized (X : M2 K) (δ ζ μ : K) (h1 : num X ζ = μ * ζ) (h2 : den X ζ = μ) :
    num (one + δ • X) ζ = (1 + δ * μ) * ζ ∧ den (one + δ • X) ζ = 1 + δ * μ := by
  simp only [num, den] at *
  constructor
  · simp; linear_combination δ * h1
  · simp; linear_combination δ * h2

end Semigroup.PartI
