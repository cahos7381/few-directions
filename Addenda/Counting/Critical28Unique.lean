module

public import Addenda.Counting.Critical28Sparse

/-!
# The unique-representation inequality and rigidity on the partial orbit
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

theorem Alone.lower (hb : Alone B b) (hu : UnitSet B) :
    2*B.card≤(B*B).card+1 := by
  have hn := unit_ne (hu _ hb.1)
  have hi := inv_ne_zero hn
  have ha : 1∈shift b⁻¹ B := mem_shift.mpr ⟨_,hb.1,inv_mul_cancel₀ hn⟩
  have hw : ∀ x∈shift b⁻¹ B, ∀ y∈shift b⁻¹ B, x*y=1 → x=1 := by
    intro x hx y hy he
    obtain ⟨u,hu',rfl⟩ := mem_shift.mp hx
    obtain ⟨v,hv',rfl⟩ := mem_shift.mp hy
    rw [mul_mul_mul_comm,←mul_inv_rev] at he
    have hm := hb.2 _ hu' _ hv' ((inv_mul_eq_one₀ (mul_ne_zero hn hn)).mp he).symm
    rw [hm,inv_mul_cancel₀ hn]
  suffices 2*(shift b⁻¹ B).card≤(shift b⁻¹ B*shift b⁻¹ B).card+1 by
    rwa [shift_product,shift_size (pow_ne_zero _ hi),shift_size hi] at this
  obtain ⟨D,hd⟩ := exists_lift (unit_shift
    (show ‖b⁻¹‖=1 by rw [norm_inv,hu _ hb.1,inv_one]) hu)
  rw [←hd] at hw ha ⊢
  have he : Energy.UniqueOne D D := by
    have ho : (1:ℂˣ)∈D := mem_coords.mp ha
    refine ⟨ho,ho,fun x hx y hy hm => Units.ext (hw _ (mem_coords.mpr hx) _
      (mem_coords.mpr hy) ?_)⟩
    exact congrArg (fun x : ℂˣ => (x:ℂ)) hm
  rw [show coords D*coords D=coords (D*D) from
       (image_mul (Units.coeHom ℂ) (s:=D) (t:=D)).symm,card_coords,card_coords,two_mul]
  exact Energy.scherk he

namespace Sparse

variable (s : Sparse A h b) (hu : UnitSet A) (hr : RigidChoice (A*A))
include s hu

theorem projection_lower : 2*(proj h A).card≤(proj h (A*A)).card+1 := by
  rw [proj_sq]
  exact (s.alone hu).lower (power_unit hu h)

theorem slice_rigid (hr : RigidChoice (A*A)) :
    RigidChoice (slice h (A*A) (b*b)) := by
  intro w hw
  obtain ⟨x,hx⟩ := in_fibre s.mem
  have hv : x*x∈slice h (A*A) (b*b) := by
    rw [s.inner hu]
    exact mul_mem_mul hx hx
  have hz : w^h=1 := by
    have hi := (in_slice.mp (hw _ hv)).2
    rw [mul_pow,(in_slice.mp hv).2] at hi
    have hn := unit_ne (power_unit hu h _ s.mem)
    exact mul_right_cancel₀ (mul_ne_zero hn hn) (hi.trans (one_mul _).symm)
  apply hr
  intro z ht
  by_cases h₀ : z^h=b*b
  · exact slice_sub (hw _ (in_slice.mpr ⟨ht,h₀⟩))
  exact s.outer hu (by rw [mul_pow,hz,one_mul];exact in_proj.mpr ⟨_,ht,rfl⟩)
    (by rw [mul_pow,hz,one_mul];exact h₀)

theorem slice_lower (hr : RigidChoice (A*A)) :
    2*(slice h A b).card≤(slice h (A*A) (b*b)).card+1 := by
  have hr' := s.slice_rigid hu hr
  rw [s.inner hu] at hr' ⊢
  by_cases hv : (slice h A b * slice h A b).card<2*(slice h A b).card
  · exact (phase_bound (slice_unit hu h b) hr' hv).le
  omega

theorem total :
    (A*A).card = ((proj h (A*A)).card-1)*h + (slice h (A*A) (b*b)).card := by
  have hb : b*b∈proj h (A*A) := by rw [proj_sq];exact mul_mem_mul s.mem s.mem
  have hs : UnitSet ((proj h (A*A)).erase (b*b)) :=
    fun _ hx => power_unit (hu.prod hu) h _ (mem_erase.mp hx).2
  have hd : Disjoint (Phase.lift h ((proj h (A*A)).erase (b*b)))
      (slice h (A*A) (b*b)) :=
    disjoint_left.mpr fun _ hx hy => (mem_erase.mp ((mem_lift s.pos).mp hx)).1 (in_slice.mp hy).2
  exact (congrArg Finset.card (s.products hu)).trans (by
    rw [card_union_of_disjoint hd,card_lift s.pos hs,card_erase_of_mem hb])

theorem cap :
    (Phase.lift h ((proj h A).erase b) ∪ slice h A b).card =
      ((proj h A).card-1)*h + (slice h A b).card := by
  have hs : UnitSet ((proj h A).erase b) :=
    fun _ hx => power_unit hu h _ (mem_erase.mp hx).2
  have hd : Disjoint (Phase.lift h ((proj h A).erase b)) (slice h A b) :=
    disjoint_left.mpr fun _ hx hy => (mem_erase.mp ((mem_lift s.pos).mp hx)).1 (in_slice.mp hy).2
  rw [card_union_of_disjoint hd,card_lift s.pos hs,card_erase_of_mem s.mem]

end Sparse

end Critical

end Bands
end Directions
