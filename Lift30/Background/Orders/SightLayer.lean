module

public import Lift30.Background.Orders.SightDensity

/-!
# A polygon metric and one rational direction determine all directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

theorem regular.layer (hr : regular P (lines P).card) (hm : 0<(lines P).card) :
    ∃ q : ℂ, ‖q‖=1 ∧ codes P = Directions.layer (lines P).card q := by
  obtain ⟨u,v,hu,hv⟩ := hr
  let q := (-1:ℂ)/Directions.code u
  have hq : ‖q‖=1 := by rw [show q=_ from rfl,norm_div,unit_code hu];simp
  refine ⟨q,hq,eq_of_subset_of_card_le ?_ ?_⟩
  · intro d hd
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hd
    have h₁ : v+u*x ≠ v+u*y := by simpa [hu] using hne
    have he := code_chord (roots_unit hm (hv x hx)) (roots_unit hm (hv y hy)) h₁
    rw [add_sub_add_left_eq_sub,←mul_sub,code_mul] at he
    refine mem_image.mpr ⟨_,mul_mem_roots hm (hv x hx) (hv y hy),?_⟩
    have hw := unit_ne (unit_code hu)
    unfold q
    field_simp
    linear_combination -he
  rw [card_layer hm (unit_ne hq),card_lines]

theorem change_phase (hh : 0<h) (hq : q≠0) (hd : d∈layer h q) :
    layer h q = layer h d := by
  have hn : d≠0 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    exact mul_ne_zero hq (unit_ne (roots_unit hh ha))
  ext x
  rw [mem_layer hh hq,mem_layer hh hn,(mem_layer hh hq).mp hd]

theorem nonempty (h : 0<countPairs P) : (rationalCodes P).Nonempty := by
  by_contra he
  apply h.ne'
  apply sum_eq_zero
  intro z hz
  refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun x hx => ?_))
  obtain ⟨hx,hr⟩ := mem_filter.mp hx
  exact he ⟨_,mem_filter.mpr ⟨code_sub_mem hx hz (sub_ne_zero.mp hr.1),rational_iff.mp hr⟩⟩

theorem regular.all (hr : regular P (lines P).card) (hm : 0<(lines P).card)
    (he : 0<countPairs P) : rationalCodes P = codes P := by
  obtain ⟨q,hq,hd⟩ := hr.layer hm
  obtain ⟨d,h⟩ := nonempty he
  obtain ⟨hd',k,hk,he'⟩ := mem_filter.mp h
  rw [hd] at hd'
  rw [change_phase hm (unit_ne hq) hd'] at hd
  refine Subset.antisymm (filter_subset ..) (fun x hx => mem_filter.mpr ⟨hx,?_⟩)
  rw [hd] at hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  refine ⟨k*(lines P).card,Nat.mul_pos hk hm,?_⟩
  rw [mul_pow,pow_mul,he',one_pow,mul_comm k _,pow_mul,(mem_roots hm).mp hy,one_pow,mul_one]

end Sight

end Directions
