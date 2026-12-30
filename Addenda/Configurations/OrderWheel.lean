module

public import Addenda.Configurations.OrderReal
public import Lift30.Background.Orders.Torsion

/-!
# Counting common directions before and after a reduction to finite order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Conductor

open Directions.Torsion IntermediateField

variable {x y u v w z p q : ℂ} {n h d e k : ℕ}

def common (h : ℕ) (p q : ℂ) := (roots h).image (fan p) ∩ (roots h).image (fan q)

theorem mem_common : w ∈ common h p q ↔
    (∃ x ∈ roots h, fan p x = w) ∧ (∃ y ∈ roots h, fan q y = w) := by
  rw [common,mem_inter,mem_image,mem_image]

theorem wheel_count (hh : 0 < h) (ho : ‖p‖ ≠ 1) (ho' : ‖q‖ ≠ 1)
    (hcut : ∀ {x y : ℂ}, (∃ m : ℕ, 0 < m ∧ x^m = 1) →
      (∃ m : ℕ, 0 < m ∧ y^m = 1) → fan p x = fan q y → x^h = 1 ∧ y^h = 1) :
    (wheel 1 p ∩ wheel 1 q).Finite ∧
      (wheel 1 p ∩ wheel 1 q).ncard = (common h p q).card := by
  classical
  let S := (roots h).filter fun t => fan p t ∈ (roots h).image (fan q)
  let r := fun t => ray (t-p)
  have hn {a t : ℂ} (ha : ‖a‖ ≠ 1) (ht : ∃ m : ℕ, 0 < m ∧ t^m = 1) : t-a ≠ 0 := by
    obtain ⟨m,hm,he⟩ := ht
    exact sub_ne_zero.mpr (fun h => ha (h ▸ norm_eq_one_of_pow_eq_one he hm.ne'))
  have hs {t : ℂ} (ht : t ∈ roots h) : ∃ m : ℕ, 0 < m ∧ t^m = 1 :=
    ⟨h,hh,(mem_roots hh).mp ht⟩
  have hc : common h p q = S.image (fan p) := by
    ext a
    rw [mem_common,mem_image]
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hw⟩
      exact ⟨t,mem_filter.mpr ⟨ht,mem_image.mpr hw⟩,rfl⟩
    rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,(mem_filter.mp ht).1,rfl⟩,mem_image.mp (mem_filter.mp ht).2⟩
  have he : wheel 1 p ∩ wheel 1 q = ↑(S.image r) := by
    ext L
    simp only [Set.mem_inter_iff,wheel,Set.mem_ofPred_eq,one_mul,mem_coe,mem_image]
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,⟨a,ha,h⟩⟩
      have hm := (ray_eq_iff (hn ho ht) (hn ho' ha)).mp h
      have hr := hcut ht ha hm
      exact ⟨t,mem_filter.mpr ⟨(mem_roots hh).mpr hr.1,
        mem_image.mpr ⟨a,(mem_roots hh).mpr hr.2,hm.symm⟩⟩,rfl⟩
    rintro ⟨t,ht,rfl⟩
    have ht' := hs (mem_filter.mp ht).1
    obtain ⟨a,ha,h⟩ := mem_image.mp (mem_filter.mp ht).2
    exact ⟨⟨t,ht',rfl⟩,⟨a,hs ha,(ray_eq_iff (hn ho ht') (hn ho' (hs ha))).mpr h.symm⟩⟩
  rw [he,hc,Set.ncard_coe_finset]
  refine ⟨finite_toSet _,card_image_eq_of_fibers ?_⟩
  intro i hi j hj
  exact ray_eq_iff (hn ho (hs (mem_filter.mp hi).1)) (hn ho (hs (mem_filter.mp hj).1))

end Conductor

end Directions
