/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Orders.CGMixedRank

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

/-- Every unit target admits a specialization of all rational polynomial relations,
with the last multiplier uniformly expanding. -/
def Expansion (q : Fin d → ℂ) (u : ℂ) : Prop :=
  ∀ w : Fin d → ℂ, (∀ i, ‖w i‖ = 1) →
    ∃ z : ℂ, 9 ≤ ‖z‖ ∧ ∀ f : MvPolynomial (Option (Fin d)) ℚ,
      MvPolynomial.aeval (fun i => i.elim u q) f = 0 →
      MvPolynomial.aeval (fun i => i.elim z w) f = 0

namespace Expand

abbrev Axis (d n : ℕ) := Fin d → Fin n
abbrev Index (d n : ℕ) := Fin n × Axis d n

def mon (q : Fin d → ℂ) (a : Axis d n) : ℂ := ∏ i, q i ^ (a i : ℕ)

def vector (q : Fin d → ℂ) (u : ℂ) (i : Index d n) : ℂ :=
  u ^ (i.1:ℕ) * mon q i.2

def encode {ι : Type*} [Fintype ι] (v : ι → ℂ) (f : ι → Bool) : ℂ :=
  ∑ i, if f i then v i else 0

def bit (b : Bool) : ℂ := if b then 1 else 0

def layer (q : Fin d → ℂ) (f : Axis d n → Bool) : ℂ :=
  ∑ i, bit (f i) * mon q i

/-- The specialization of a binary sum evaluated layer by layer. -/
theorem encode_layers (q : Fin d → ℂ) (u : ℂ) (f : Index d n → Bool) :
    encode (vector q u) f =
      ∑ j : Fin n, (u ^ (j:ℕ)) * layer q (fun a => f (j,a)) := by
  rw [encode, Fintype.sum_prod_type]
  refine sum_congr rfl (fun j _ => ?_)
  rw [layer, mul_sum]
  refine sum_congr rfl (fun a _ => ?_)
  simp [bit, vector]

def formal (f : Index d n → Bool) : MvPolynomial (Option (Fin d)) ℚ :=
  ∑ a, if f a then MvPolynomial.X (none : Option (Fin d)) ^ (a.1:ℕ) *
      (∏ i, MvPolynomial.X (some i) ^ (a.2 i:ℕ)) else 0

theorem formal_eval (q : Fin d → ℂ) (u : ℂ) (f : Index d n → Bool) :
    MvPolynomial.aeval (fun i => i.elim u q) (formal f) = encode (vector q u) f := by
  simp [formal, encode, apply_ite, map_prod, vector, mon]

theorem specialize {u : ℂ} (he : Expansion q u) (w : Fin d → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    ∃ z : ℂ, 9 ≤ ‖z‖ ∧ ∀ f g : Index d n → Bool,
      encode (vector q u) f = encode (vector q u) g →
      encode (vector w z) f = encode (vector w z) g := by
  obtain ⟨z,hz,h⟩ := he w hw
  refine ⟨z,hz,fun f g hf => ?_⟩
  have h' := h (formal f - formal g) (by rw [map_sub, formal_eval, formal_eval, hf, sub_self])
  rwa [map_sub, formal_eval, formal_eval, sub_eq_zero] at h'

end Expand

end ComplexGap


end Directions.Critical
