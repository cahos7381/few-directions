module

public import Addenda.Configurations.WitnessExact

/-!
# Counting ordered pairs and distinct directions separately
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PolygonTest

open Directions.Torsion

variable {z p q : ℂ} {i j a b : ℕ}

theorem p_off (hz : IsPrimitiveRoot z 120) : ‖eye z 28‖ ≠ 1 :=
  off hz (by decide) (by decide +kernel)

theorem q_off (hz : IsPrimitiveRoot z 120) : ‖eye z 25‖ ≠ 1 :=
  off hz (by decide) (by decide +kernel)

theorem iff_pair (hz : IsPrimitiveRoot z 120) (hi : i < 120) (hj : j < 120) :
    fan (eye z 28) (z^i) = fan (eye z 25) (z^j) ↔ (i,j) ∈ candidates := by
  rw [radial hz (by decide) (by decide) (p_off hz) (q_off hz)]
  exact ⟨necessary hz hi hj,sufficient hz⟩

theorem candidate_bounds (h : (i,j) ∈ candidates) : i < 120 ∧ j < 120 := by
  have ht : candidates.all (fun t => decide (t.1 < 120 ∧ t.2 < 120)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ht (i,j) h)

theorem pick (hi : i ∈ representatives) : ∃ j, (i,j) ∈ candidates := by
  have ht : representatives.all (fun i => candidates.any (fun t => t.1 == i)) = true := by
    decide +kernel
  obtain ⟨⟨l,j⟩,htl,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp ht i hi)
  have he : l = i := beq_iff_eq.mp h
  exact ⟨j,he ▸ htl⟩

theorem reduce (hz : IsPrimitiveRoot z 120) (hc : (i,j) ∈ candidates) :
    ∃ l ∈ representatives, fan (eye z 28) (z^l) = fan (eye z 28) (z^i) := by
  have ht : candidates.all (fun t => representatives.any (fun l =>
      decide (t.1 = l ∨ (t.1,l) ∈ [(25,21),(60,0),(99,95)]))) = true := by decide +kernel
  obtain ⟨l,hl,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp ht (i,j) hc)
  refine ⟨l,hl,Eq.symm ?_⟩
  rcases of_decide_eq_true he with e|e
  · exact congrArg (fun m => fan (eye z 28) (z^m)) e
  exact (radial hz (by decide) (by decide) (p_off hz) (p_off hz)).mpr (collapse hz e)

theorem rep_inj (hz : IsPrimitiveRoot z 120) :
    Set.InjOn (fun i => fan (eye z 28) (z^i)) ↑representatives.toFinset := by
  intro i hi j hj he
  exact distinct hz (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)
    ((radial hz (by decide) (by decide) (p_off hz) (p_off hz)).mp he)

theorem count (hz : IsPrimitiveRoot z 120) :
    ((roots 120).image (fan (eye z 28)) ∩ (roots 120).image (fan (eye z 25))).card = 13 := by
  have he : (roots 120).image (fan (eye z 28)) ∩ (roots 120).image (fan (eye z 25)) =
      representatives.toFinset.image (fun i => fan (eye z 28) (z^i)) := by
    ext d
    rw [mem_inter,mem_image,mem_image,mem_image]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,hyx⟩⟩
      obtain ⟨i,hi,rfl⟩ := hz.eq_pow_of_pow_eq_one ((mem_roots (by decide)).mp hx)
      obtain ⟨j,hj,rfl⟩ := hz.eq_pow_of_pow_eq_one ((mem_roots (by decide)).mp hy)
      obtain ⟨l,hl,he⟩ := reduce hz ((iff_pair hz hi hj).mp hyx.symm)
      exact ⟨l,List.mem_toFinset.mpr hl,he⟩
    rintro ⟨i,hi,rfl⟩
    obtain ⟨j,hj⟩ := pick (List.mem_toFinset.mp hi)
    have hb := candidate_bounds hj
    exact ⟨⟨_,vertex hz i,rfl⟩,⟨_,vertex hz j,((iff_pair hz hb.1 hb.2).mpr hj).symm⟩⟩
  rw [he,card_image_of_injOn (rep_inj hz)]
  decide +kernel


theorem ordered_count (hz : IsPrimitiveRoot z 120) :
    (((roots 120) ×ˢ (roots 120)).filter
      fun xy => fan (eye z 28) xy.1 = fan (eye z 25) xy.2).card = 22 := by
  let f : ℕ × ℕ → ℂ × ℂ := fun ij => (z^ij.1,z^ij.2)
  have hi : Set.InjOn f ↑candidates.toFinset := by
    rintro ⟨i,j⟩ h ⟨l,k⟩ h' he
    have hn := candidate_bounds (List.mem_toFinset.mp h)
    have hm := candidate_bounds (List.mem_toFinset.mp h')
    exact Prod.ext (hz.pow_inj hn.1 hm.1 (congrArg Prod.fst he))
      (hz.pow_inj hn.2 hm.2 (congrArg Prod.snd he))
  have he : (((roots 120) ×ˢ (roots 120)).filter
      fun xy => fan (eye z 28) xy.1 = fan (eye z 25) xy.2) = candidates.toFinset.image f := by
    ext ⟨x,y⟩
    rw [mem_filter,mem_product,mem_image]
    constructor
    · rintro ⟨⟨hx,hy⟩,h⟩
      obtain ⟨i,h₁,rfl⟩ := hz.eq_pow_of_pow_eq_one ((mem_roots (by decide)).mp hx)
      obtain ⟨j,h₂,rfl⟩ := hz.eq_pow_of_pow_eq_one ((mem_roots (by decide)).mp hy)
      exact ⟨(i,j),List.mem_toFinset.mpr ((iff_pair hz h₁ h₂).mp h),rfl⟩
    rintro ⟨⟨i,j⟩,h,hf⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hf
    have hc := List.mem_toFinset.mp h
    have hb := candidate_bounds hc
    exact ⟨⟨vertex hz i,vertex hz j⟩,(iff_pair hz hb.1 hb.2).mpr hc⟩
  rw [he,card_image_of_injOn hi]
  decide +kernel

end PolygonTest

end Directions
