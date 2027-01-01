/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderGuard

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

namespace Check

open ShortAsym

variable {q t : ℝ} {P : Finset ℂ}

def tips (q : ℝ) : Finset ℂ :=
  (Tripod.axes ×ˢ ({1,q} : Finset ℝ)).image Tripod.eval

theorem tips_mem {x : ℂ} : x ∈ tips q ↔
    ∃ v ∈ Tripod.axes, ∃ a : ℝ, (a = 1 ∨ a=q) ∧ x = a • v := by
  simp only [tips,mem_image,Prod.exists,mem_product,mem_insert,mem_singleton,Tripod.eval]
  constructor
  · rintro ⟨v,a,⟨hv,ha⟩,he⟩
    exact ⟨v,hv,a,ha,he.symm⟩
  rintro ⟨v,hv,a,ha,he⟩
  exact ⟨v,a,⟨hv,ha⟩,he.symm⟩

theorem tips_good (h : 1 < q) : NoOpp (tips q) := by
  intro x hx a ha he
  obtain ⟨v,hv,b,hb,rfl⟩ := tips_mem.mp hx
  obtain ⟨w,hw,c,hc,he⟩ := tips_mem.mp he
  have hp : 0 < b := by rcases hb with rfl|rfl <;> linarith
  have hu : 0 < c := by rcases hc with rfl|rfl <;> linarith
  rw [smul_smul] at he
  have hn := mul_neg_of_neg_of_pos ha hp
  have ht := (Tripod.axes_eq hv hw hn.ne he).2
  linarith

theorem arms_tripod (q t : ℝ) : arms t (tips q) = Tripod.shape q t := by
  ext x
  rw [mem_arms,Tripod.mem_shape]
  constructor
  · rintro (h|h|⟨y,hy,rfl⟩)
    · exact Or.inl h
    · obtain ⟨v,hv,b,hb,rfl⟩ := tips_mem.mp h
      exact Or.inr ⟨v,hv,b,Tripod.mem_coeffs.mpr (by tauto),rfl⟩
    obtain ⟨v,hv,b,hb,rfl⟩ := tips_mem.mp hy
    rw [smul_smul]
    exact Or.inr ⟨v,hv,-t*b,Tripod.mem_coeffs.mpr (by rcases hb with rfl|rfl <;> simp),rfl⟩
  rintro (h|⟨v,hv,b,hb,rfl⟩)
  · exact Or.inl h
  rcases Tripod.mem_coeffs.mp hb with rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl (tips_mem.mpr ⟨v,hv,1,Or.inl rfl,rfl⟩))
  · exact Or.inr (Or.inl (tips_mem.mpr ⟨v,hv,_,Or.inr rfl,rfl⟩))
  · exact Or.inr (Or.inr ⟨v,tips_mem.mpr ⟨v,hv,1,Or.inl rfl,(one_smul ..).symm⟩,rfl⟩)
  exact Or.inr (Or.inr ⟨_,tips_mem.mpr ⟨v,hv,q,Or.inr rfl,rfl⟩,by rw [smul_smul,neg_mul]⟩)

theorem tripod_balanced (h : Tripod.Valid q t) : Balanced (Tripod.shape q t) 0 := by
  rw [←arms_tripod]
  exact (tips_good h.grow).balanced (zero_lt_one.trans h.scale)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem asymmetric_guard (h : P ∈ asymmetric) :
    ∃ Q ∈ asymmetric, SameOrder P Q ∧ Balanced Q 0 ∧ Guard Q := by
  simp only [asymmetric,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,by simp [asymmetric],SameOrder.refl _,
      (tri_good (by norm_num)).balanced (by norm_num),valid_sound asym1_ok (by decide +kernel)⟩
  · exact ⟨_,by simp [asymmetric],SameOrder.refl _,
      (tri_good g_pos).balanced (zero_lt_one.trans g_pos),valid_sound asym2_ok (by decide +kernel)⟩
  · exact ⟨_,by simp [asymmetric],SameOrder.refl _,
      (thorn_good r_pos).balanced (zero_lt_one.trans r_pos),valid_sound asym3_ok (by decide +kernel)⟩
  · exact ⟨_,by simp [asymmetric],SameOrder.refl _,
      (pent_good g_pos).balanced (by linarith [g_pos]),valid_sound asym4_ok (by decide +kernel)⟩
  · exact ⟨_,by simp [asymmetric],SameOrder.refl _,tripod_balanced golden.2.2,
      valid_sound asym5_ok (by decide +kernel)⟩
  · exact ⟨_,by simp [asymmetric],order_tripods.symm,tripod_balanced golden.2.2,
      valid_sound asym5_ok (by decide +kernel)⟩
  exact ⟨_,by simp [asymmetric],SameOrder.refl _,tripod_balanced last.2.2,
    valid_sound asym7_ok (by decide +kernel)⟩

end Check

end OrderTypes

end Directions.Critical
