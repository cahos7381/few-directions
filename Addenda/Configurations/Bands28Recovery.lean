module

public import Addenda.Configurations.Bands28Palette

/-!
# Recovering the step and ruling out an extra centre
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

theorem unique_start (ha : a≠0) (hv : v≠0)
    (hd : Distinct v (L+1)) (hl : 0<L)
    (hs : shift b (arc v L)⊆shift a (arc v L)) : b=a := by
  obtain ⟨u,hu,he⟩ := mem_shift.mp (hs (mem_shift.mpr
    ⟨_,mem_arc.mpr ⟨0,hl,rfl⟩,rfl⟩))
  obtain ⟨j,hj,rfl⟩ := mem_arc.mp hu
  rw [pow_zero,mul_one] at he
  by_cases hn : j=0
  · rw [←he,hn,pow_zero,mul_one]
  obtain ⟨w,hw,ht⟩ := mem_shift.mp (hs (mem_shift.mpr
    ⟨_,mem_arc.mpr ⟨L-j,by omega,rfl⟩,rfl⟩))
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hw
  rw [←he,mul_assoc,←pow_add,Nat.add_sub_of_le hj.le] at ht
  exact (hi.ne (hd.inj hv (by omega) (by omega) (mul_left_cancel₀ ha ht))).elim

theorem recover (hu : UnitSet X) (hc : X.card=k) (hk : 2≤k)
    (ha : a≠0) (hv : v≠0) (hd : Distinct v (2*k))
    (hs : X*X⊆shift a (arc v (2*k-1))) (hn : v^(2*k)≠1) :
    ∃ b, ‖b‖=1 ∧ b^2=a ∧ X=shift b (arc v k) := by
  obtain ⟨b,hb,hx⟩ := (interval hu ha hv hd hs (by omega)).2 hc.ge hn
  rw [hx,shift_product,arc_products (by omega)] at hs
  have hd' : Distinct v (2*k-1+1) := by rwa [show 2*k-1+1=2*k by omega]
  exact ⟨b,hb,unique_start ha hv hd' (by omega) hs,hx⟩

theorem neg_square_gap (hv : v≠0) (hk : 2≤k) (hd : Distinct v (2*k+1))
    (hs : ∀ i<k, -(v^i)^2∈arc v (2*k-1)) : False := by
  have h := hs 0 (by omega)
  rw [pow_zero,one_pow] at h
  obtain ⟨j,hj,he⟩ := mem_arc.mp h
  have hj' : 0<j := Nat.pos_of_ne_zero (by rintro rfl;norm_num at he)
  let i := (2*k-j)/2
  have hi : i<k := by unfold i;omega
  obtain ⟨l,hl,ht⟩ := mem_arc.mp (hs i hi)
  rw [←neg_one_mul,←he,←pow_mul,←pow_add] at ht
  have := hd.inj hv (by omega) (by unfold i;omega) ht
  unfold i at this
  omega

namespace Reading
variable (s : Reading P h k F X)
include s

theorem card : P.card ≤ k*h + 1 := by
  have hl := s.sample.size
  rw [s.size] at hl
  have hc : (P.image F).card-1 ≤ ((P.image F).erase 0).card := pred_card_le_card_erase
  rw [card_image_of_injective _ F.injective] at hc
  omega

theorem odd (hg : General P) (hk : 1≤k) (hz : 0∈P.image F) : Odd h := by
  have hu : AntipodeFree ((P.image F).erase 0) := General.antipodeFree
    (by rw [insert_erase hz];exact hg.image_affine F) s.sample.norm
  have hp := s.sample.pos
  apply Nat.not_even_iff_odd.mp
  intro he
  have hc := hu.card_le s.sample.inside (by
    intro x hx
    rwa [mem_lift hp,he.neg_pow,←mem_lift hp])
  rw [card_lift hp s.sample.unit,s.size] at hc
  have ht := s.sample.budget
  rw [s.size] at ht
  have := Nat.mul_le_mul_right h hk
  rw [one_mul] at this
  omega

theorem rays (hg : General P) (hk : 1≤k) (hz : 0∈P.image F) :
    ∀ x∈X, -(x^2)∈X*X := by
  intro x hx
  obtain ⟨z,hz',rfl⟩ := mem_image.mp (s.phase.symm.subset hx)
  have hc := code_sub_mem (mem_erase.mp hz').2 hz (mem_erase.mp hz').1
  rw [sub_zero,code_unit (s.sample.norm _ hz'),s.keeps,s.actual,mem_palette s.sample.pos,
    (s.odd hg hk hz).neg_pow,←pow_mul,mul_comm 2,pow_mul] at hc
  exact hc

theorem no_centre (hg : General P) (hk : 2≤k) (hb : b≠0)
    (hv : v≠0) (hd : Distinct v (2*k+1)) (hx : X=shift b (arc v k)) :
    0∉P.image F := by
  intro hz
  have ht := s.rays hg (by omega) hz
  rw [hx,shift_product,arc_products (by omega)] at ht
  apply neg_square_gap hv hk hd
  intro i hi
  obtain ⟨w,hw,he⟩ := mem_shift.mp (ht _ (mem_shift.mpr ⟨_,mem_arc.mpr ⟨i,hi,rfl⟩,rfl⟩))
  rw [mul_pow,←mul_neg] at he
  exact (mul_left_cancel₀ (pow_ne_zero 2 hb) he) ▸ hw

end Reading

theorem above (hd : Distinct v (2*k)) (hn : v^(2*k)≠1) : Distinct v (2*k+1) := by
  intro i hi ht
  by_cases he : i=2*k
  · rwa [he]
  exact hd _ hi (by omega)

/-- A short arc of allowed direction layers forces the actual radius,
the step of the vertex layers and all the allowed directions. -/
theorem recovery (hg : General P) (hh : 0<h) (hk : 2≤k)
    (ha : ‖a‖=1) (hv : ‖v‖=1) (hd : Distinct v (2*k+1))
    (hs : codes P⊆Palette h (shift a (arc v (2*k-1))))
    (hn : large P.card (2*k-1)) (hc : (2*k-1)*h+7≤2*P.card) :
    codes P=Palette h (shift a (arc v (2*k-1))) ∧ P.card≤k*h ∧
      ∃ (F : PlaneMap) (b : ℂ), codes (P.image F)=codes P ∧ ‖b‖=1 ∧ b^2=a ∧
        Packed (P.image F) (shift b (arc v k)) h := by
  have hd' : Distinct v (2*k) := fun i hi ht => hd i hi (by omega)
  obtain ⟨F,X,s,hx⟩ := read hg hh hk ha hv hd' hs hn hc
  obtain ⟨b,hb,he,ht⟩ := recover s.sample.unit s.size hk (unit_ne ha) (unit_ne hv) hd' hx
    (hd _ (by omega) (by omega))
  have hz := s.no_centre hg hk (unit_ne hb) (unit_ne hv) hd ht
  have hw := s.sample
  have hu := s.sample.size
  rw [s.size,erase_eq_of_notMem hz,card_image_of_injective _ F.injective] at hu
  rw [ht,erase_eq_of_notMem hz] at hw
  exact ⟨by rw [s.actual,ht,shift_product,arc_products (by omega),he],hu,F,b,s.keeps,hb,he,hw⟩

end Bands
end Directions
