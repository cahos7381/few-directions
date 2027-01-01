/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCSize

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! A bounded cover controls every inverse neighbourhood sum. -/

namespace Frame

open Real

variable {q : ℂ} {n D P : ℕ} {B : Finset ℂ} (F : Frame q n D P B)

theorem local_inverse (A : Finset ℂ) (y : ℂ) :
    ∑ x∈hood A F.large y, 1 / volume A F.small x ≤ (D:ℝ) := by
  obtain ⟨f,hf⟩ := F.cover
  let S := hood A F.large y
  let T (i : Fin D) := S.filter fun z => f (z-y)=i
  have hh (i : Fin D) (x : ℂ) (hx : x∈T i) : T i ⊆ hood A F.small x := by
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hz,hzy⟩ := member.mp hz
    have hv := hf (z-y) hzy (x-y) (member.mp hx).2 (hz'.trans hx'.symm)
    exact member.mpr ⟨hz,by simpa using hv⟩
  have hu (i : Fin D) : ∑ x∈T i, 1 / volume A F.small x ≤ 1 := by
    rcases (T i).eq_empty_or_nonempty with he | he
    · simp [he]
    have ht : 0<((T i).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr he)
    calc
      _ ≤ ∑ _x∈T i, 1/((T i).card:ℝ) := sum_le_sum fun x hx =>
        one_div_le_one_div_of_le ht (Nat.cast_le.mpr (card_le_card (hh _ x hx)))
      _ = _ := by rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,div_self ht.ne']
  calc
    _ = ∑ i : Fin D, ∑ x∈T i, 1/volume A F.small x := by
      unfold T S
      rw [sum_fiberwise]
    _ ≤ ∑ _i : Fin D, (1:ℝ) := sum_le_sum fun i _ => hu i
    _ = _ := by simp

theorem ratio_estimate (A C : Finset ℂ) :
    ∑ x∈A, volume C F.large x / volume A F.small x ≤ (C.card:ℝ)*D := by
  calc
    _ = ∑ x∈A, volume C F.large x * (1 / volume A F.small x) := by simp [div_eq_mul_inv]
    _ = ∑ y∈C, ∑ x∈hood A F.large y, 1 / volume A F.small x :=
      transpose A C F.opposite (fun x => 1/volume A F.small x)
    _ ≤ ∑ _y∈C, (D:ℝ) := sum_le_sum fun y _ => F.local_inverse A y
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end Frame

end LocalSize

end ComplexGap

end Directions.Critical
