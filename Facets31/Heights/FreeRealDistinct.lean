/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeRealSums

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

open Label

namespace Parameters

variable {d r : ℕ} (P : Parameters d r)

/-! Distinct unordered pairs have distinct directions. On the auxiliary
parabola the label of a chord determines the sum of the two heights. -/

variable {x y z w : Point}

theorem slope_unique (hx : x∈P.scene) (hy : y∈P.scene) (hz : z∈P.scene)
    (hw : w∈P.scene) (hxy : x≠y) (hzw : z≠w)
    (he : ComplexGap.slope x y=ComplexGap.slope z w) :
    (x=z ∧ y=w) ∨ (x=w ∧ y=z) := by
  have hn := P.height_distinct hx hy hxy
  have hm := P.height_distinct hz hw hzw
  rw [ComplexGap.slope,ComplexGap.slope,ite_eq_right hn,ite_eq_right hm,Option.some.injEq,
    div_eq_div_iff (sub_ne_zero.mpr hn) (sub_ne_zero.mpr hm)] at he
  obtain ⟨f,hf,h⟩ := P.projection
  obtain ⟨hx₀,hx₁⟩ := h x hx
  obtain ⟨hy₀,hy₁⟩ := h y hy
  obtain ⟨hz₀,hz₁⟩ := h z hz
  obtain ⟨hw₀,hw₁⟩ := h w hw
  have hu := congrArg f he
  rw [mul_comm (y.1-x.1),mul_comm (w.1-z.1),hf (sub_mem hz₀ hw₀),hf (sub_mem hx₀ hy₀),
    map_sub,map_sub,hx₁,hy₁,hz₁,hw₁,quad,quad,quad,quad] at hu
  apply P.sum_unique hx hy hz hw hxy
  apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hn) (sub_ne_zero.mpr hm))
  linear_combination -hu

theorem fiber {s : Option ℂ} (hs : s∈directions P.scene) :
    (P.scene.offDiag.filter fun a => ComplexGap.slope a.1 a.2=s).card=2 := by
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hs
  obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp h
  change x∈P.scene at hx
  change y∈P.scene at hy
  change x≠y at hxy
  have hu : (P.scene.offDiag.filter fun a => ComplexGap.slope a.1 a.2=ComplexGap.slope x y) =
      {(x,y),(y,x)} := by
    ext ⟨z,w⟩
    constructor
    · intro hzw
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hzw
      obtain ⟨hz,hw,hn⟩ := mem_offDiag.mp h₁
      rcases P.slope_unique hz hw hx hy hn hxy h₂ with ⟨he,he'⟩|⟨he,he'⟩
      · exact mem_insert.mpr (Or.inl (Prod.ext he he'))
      exact mem_insert_of_mem (mem_singleton.mpr (Prod.ext he he'))
    intro hzw
    rcases mem_insert.mp hzw with he|he
    · rw [he]
      exact mem_filter.mpr ⟨h,rfl⟩
    rw [mem_singleton.mp he]
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy,hx,hxy.symm⟩,slope_symm y x⟩
  exact (congrArg Finset.card hu).trans (card_pair (fun he => hxy (Prod.mk.inj he).1))

theorem distinct : (directions P.scene).card=(d+1).choose 2 := by
  have hh : P.scene.offDiag.card=∑ s∈directions P.scene,
      (P.scene.offDiag.filter fun a => ComplexGap.slope a.1 a.2=s).card :=
    card_eq_sum_card_fiberwise (f:=fun a : Point × Point => ComplexGap.slope a.1 a.2)
      (fun _ h => mem_image_of_mem _ h)
  rw [offDiag_card,P.card,sum_congr rfl (fun _ hs => P.fiber hs),sum_const,nsmul_eq_mul] at hh
  rw [Nat.choose_two_right,Nat.mul_sub_one,hh,Nat.mul_div_cancel _ (by decide),Nat.cast_id]

end Parameters

end Directions.Critical.ComplexGap.Levels.Free
