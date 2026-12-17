/-
Copyright (c) 2026 Epameinondas A. Diamantopoulos.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Common definitions: 2×2 matrices, Möbius maps, the operators Λ_N

Matrices are stored by their entries `[[a, b], [c, d]]`.  All identities in this
library are algebraic, so we work over an arbitrary field `K` (the papers use
`K = ℝ` for the matrices and `K = ℂ` for the variable `z`; the identities hold
verbatim over `ℂ`, where real matrices are a special case).
-/

namespace Semigroup

/-- A 2×2 matrix `[[a, b], [c, d]]`. -/
@[ext] structure M2 (K : Type*) where
  a : K
  b : K
  c : K
  d : K

variable {K : Type*} [Field K]

namespace M2

def mul (A B : M2 K) : M2 K :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
   A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩

instance : Mul (M2 K) := ⟨mul⟩
instance : Add (M2 K) := ⟨fun A B => ⟨A.a + B.a, A.b + B.b, A.c + B.c, A.d + B.d⟩⟩
instance : SMul K (M2 K) := ⟨fun k A => ⟨k * A.a, k * A.b, k * A.c, k * A.d⟩⟩

/-- The identity matrix. -/
def one : M2 K := ⟨1, 0, 0, 1⟩

/-- `Σ = [[0,1],[1,0]]`. -/
def sig : M2 K := ⟨0, 1, 1, 0⟩

def det (A : M2 K) : K := A.a * A.d - A.b * A.c
def tr (A : M2 K) : K := A.a + A.d

/-- `N† = Π Nᵀ Π = [[a, -c], [-b, d]]`. -/
def dag (A : M2 K) : M2 K := ⟨A.a, -A.c, -A.b, A.d⟩

@[simp] lemma mul_a (A B : M2 K) : (A * B).a = A.a * B.a + A.b * B.c := rfl
@[simp] lemma mul_b (A B : M2 K) : (A * B).b = A.a * B.b + A.b * B.d := rfl
@[simp] lemma mul_c (A B : M2 K) : (A * B).c = A.c * B.a + A.d * B.c := rfl
@[simp] lemma mul_d (A B : M2 K) : (A * B).d = A.c * B.b + A.d * B.d := rfl
@[simp] lemma add_a (A B : M2 K) : (A + B).a = A.a + B.a := rfl
@[simp] lemma add_b (A B : M2 K) : (A + B).b = A.b + B.b := rfl
@[simp] lemma add_c (A B : M2 K) : (A + B).c = A.c + B.c := rfl
@[simp] lemma add_d (A B : M2 K) : (A + B).d = A.d + B.d := rfl
@[simp] lemma smul_a (k : K) (A : M2 K) : (k • A).a = k * A.a := rfl
@[simp] lemma smul_b (k : K) (A : M2 K) : (k • A).b = k * A.b := rfl
@[simp] lemma smul_c (k : K) (A : M2 K) : (k • A).c = k * A.c := rfl
@[simp] lemma smul_d (k : K) (A : M2 K) : (k • A).d = k * A.d := rfl
@[simp] lemma one_a : (one : M2 K).a = 1 := rfl
@[simp] lemma one_b : (one : M2 K).b = 0 := rfl
@[simp] lemma one_c : (one : M2 K).c = 0 := rfl
@[simp] lemma one_d : (one : M2 K).d = 1 := rfl
@[simp] lemma sig_a : (sig : M2 K).a = 0 := rfl
@[simp] lemma sig_b : (sig : M2 K).b = 1 := rfl
@[simp] lemma sig_c : (sig : M2 K).c = 1 := rfl
@[simp] lemma sig_d : (sig : M2 K).d = 0 := rfl
@[simp] lemma dag_a (A : M2 K) : (dag A).a = A.a := rfl
@[simp] lemma dag_b (A : M2 K) : (dag A).b = -A.c := rfl
@[simp] lemma dag_c (A : M2 K) : (dag A).c = -A.b := rfl
@[simp] lemma dag_d (A : M2 K) : (dag A).d = A.d := rfl

end M2

open M2

/-- The Möbius map `γ_N(z) = (a z + b) / (c z + d)`. -/
def mob (N : M2 K) (z : K) : K := (N.a * z + N.b) / (N.c * z + N.d)

/-- The denominator `c z + d` (the bottom row of `N` applied to `(z,1)`). -/
def den (N : M2 K) (z : K) : K := N.c * z + N.d

/-- The numerator `a z + b` (the top row of `N` applied to `(z,1)`). -/
def num (N : M2 K) (z : K) : K := N.a * z + N.b

/-- `Q_N(z) = c z² + (d - a) z - b`, whose zeros are the fixed points of `γ_N`. -/
def Q (N : M2 K) (z : K) : K := N.c * z ^ 2 + (N.d - N.a) * z - N.b

/-- `Λ_N f(z) = f(γ_N(z)) / (c z + d)`. -/
def Λ (N : M2 K) (f : K → K) : K → K := fun z => f (mob N z) / den N z

/-- Projection `E_p` of the pair `(p, q)`, both finite, `p ≠ q`. -/
def Ep (p q : K) : M2 K := (1 / (p - q)) • (⟨p, -(p * q), 1, -q⟩ : M2 K)

/-- Projection `E_p` of the pair `(p, ∞)`. -/
def EpInf (p : K) : M2 K := ⟨0, p, 0, 1⟩

/-- Projection `E_∞` of the pair `(p, ∞)`. -/
def EInf (p : K) : M2 K := ⟨1, -p, 0, 0⟩

end Semigroup
