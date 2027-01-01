/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Growth.CGKhovWords

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A stars and bars count by deleting one letter. -/

namespace ComplexGap

namespace Khovanskii

open TaperD
open scoped Topology Pointwise

variable {d n : ℕ}

theorem zero_words (d : ℕ) : words d 0={0} := by
  ext a
  rw [mem_singleton,mem_words]
  constructor
  · intro h
    funext i
    exact Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.le)
  rintro rfl
  simp

theorem word_unit_sum (n : ℕ) (i : Fin (d+1)) :
    ∑ a∈words d (n+1),a i = ∑ a∈words d n,(a i+1) := by
  let Y := (words d (n+1)).filter fun a => 0<a i
  have hy : ∑ a∈Y,a i = ∑ a∈words d (n+1),a i := by
    apply sum_subset (filter_subset ..)
    intro a ha hn
    exact Nat.eq_zero_of_not_pos (fun hp => hn (mem_filter.mpr ⟨ha,hp⟩))
  have he : Y=(words d n).image (·+TaperD.unit i) := by
    ext a
    constructor
    · intro ha
      obtain ⟨ha,h⟩ := mem_filter.mp ha
      refine mem_image.mpr ⟨a-TaperD.unit i,mem_words.mpr ?_,peel h⟩
      apply Nat.add_right_cancel (m:=1)
      rw [←sum_unit _ i,peel h,mem_words.mp ha]
    intro ha
    obtain ⟨a,hat,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_words.mpr (by rw [sum_unit,mem_words.mp hat]),by simp [TaperD.unit]⟩
  rw [←hy,he,sum_image (add_left_injective _).injOn]
  simp [TaperD.unit]

theorem word_rec (d n : ℕ) :
    (n+1)*(words d (n+1)).card=(n+1+d)*(words d n).card := by
  have hh := sum_congr (s₁:=univ) rfl (fun i _ => word_unit_sum (d:=d) n i)
  rw [sum_comm,sum_comm (s:=univ) (t:=words d n)] at hh
  have he : ∀ a∈words d (n+1), ∑ i,a i=n+1 := fun _ ha => mem_words.mp ha
  have he' : ∀ a∈words d n, ∑ i,(a i+1)=n+1+d := by
    intro a ha
    rw [sum_add_distrib,mem_words.mp ha,sum_const,card_univ,Fintype.card_fin]
    simp [add_comm 1,add_assoc]
  rw [sum_congr rfl he,sum_congr rfl he',sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    mul_comm,mul_comm _ (n+1+d)] at hh
  exact hh

theorem card_words (d n : ℕ) : (words d n).card=(n+d).choose d := by
  induction n with
  | zero => simp [zero_words]
  | succ n ih =>
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
    rw [word_rec,ih,mul_comm,add_right_comm n 1 d,Nat.choose_mul_succ_eq,mul_comm]
    have : n+d+1-d=n+1 := by omega
    rw [this]

end Khovanskii

end ComplexGap

end Directions.Critical
