/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCPull

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! A finite-size entropy estimate with unit coefficient in the
logarithmic replacement term. -/

namespace Frame

open Real

variable {q : ℂ} {n D P e E : ℕ} {A B : Finset ℂ} (F : Frame q n D P B)

include F in
theorem finite_bound (hB : B.Nonempty) (hD : 0<D) (hP : 0<P)
    (ha : A.Nonempty) (hd : Action A e q) (hh : Moves A E B) :
    (A.card:ℝ)*(log B.card - log ((D:ℝ)*P) - D) ≤
      n*(e:ℝ)*(log A.card+D) + (B.card:ℝ)*E := by
  obtain ⟨b,_,h⟩ := power_action hd n
  obtain ⟨_,hq,_⟩ := hd
  have ha' : (1:ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr ha
  have h₁ := F.gain hB hD hP hh
  have h₂ := F.enlarge_energy A
  have h₃ := F.replace_cost A (A.image (fun x => q^n*x+b))
  rw [← F.pull_eq (b:=b) hq A] at h₃
  have hc := (Nat.cast_le (α:=ℝ)).mpr (removed h)
  rw [Nat.cast_mul] at hc
  have h₄ := h₃.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right hc (add_nonneg (log_nonneg ha') (Nat.cast_nonneg D))) _)
  linarith only [h₁,h₂,h₄]

end Frame

end LocalSize

end ComplexGap

end Directions.Critical
