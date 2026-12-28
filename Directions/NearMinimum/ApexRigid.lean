module

public import Directions.NearMinimum.ApexAxis
public import Directions.Occupancy.Shapes
public import Directions.NearMinimum.Pentagon

/-!
# Affine recognition of the two examples with a pole

Mapping any five points from the unit circle to the unit circle forces
an affine map to fix its centre. This both distinguishes the examples
from the centred family and separates the odd and even base polygons.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {S P Q : Finset ℂ} {p z : ℂ} {F : PlaneMap}

theorem fixed_centre (F : PlaneMap) (hc : 5 ≤ S.card) (hu : Phase.UnitSet S)
    (hv : ∀ x ∈ S, ‖F x‖ = 1) : F 0 = 0 := by
  let u := F.linear 1
  let v := F.linear I
  let w := F 0
  have h (x : ℂ) (hx : x ∈ S) :
      normSq u * x.re^2 + 2*(u.re*v.re + u.im*v.im)*x.re*x.im + normSq v * x.im^2 +
      2*(u.re*w.re + u.im*w.im)*x.re + 2*(v.re*w.re + v.im*w.im)*x.im +
      (normSq w - 1) = 0 := by
    have he : normSq (x.re • u + x.im • v + w) = 1 := by
      rw [← affine_coords,normSq_eq_norm_sq,hv x hx,one_pow]
    simp only [normSq_apply,add_re,add_im,real_smul,mul_re,mul_im,ofReal_re,ofReal_im] at he ⊢
    linear_combination he
  obtain ⟨_,_,hd,he,_⟩ := circle_unique hc hu h
  obtain ⟨x,hx⟩ := F.surjective 0
  have h0 : x.re • u + x.im • v + w = 0 := by rw [← affine_coords,hx]
  have hr := congrArg re h0
  have hi := congrArg im h0
  simp only [add_re,add_im,real_smul,mul_re,mul_im,ofReal_re,ofReal_im,zero_re,zero_im] at hr hi
  have hw : normSq w = 0 := by
    rw [normSq_apply]
    linear_combination w.re*hr + w.im*hi - x.re/2*hd - x.im/2*he
  exact normSq_eq_zero.mp hw

theorem CentredEllipse.image (h : CentredEllipse P p) (F : PlaneMap) :
    CentredEllipse (P.image F) (F p) := by
  obtain ⟨G,hG,hi⟩ := h
  refine ⟨F.symm.trans G,by simp [hG],?_⟩
  intro x hx hn
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  simpa using hi y hy (ne_of_apply_ne F hn)

theorem SingleInterior.unique_point (h : SingleInterior P p) (h' : SingleInterior P z) : p = z :=
  Classical.byContradiction (fun he => h.not_vertex (h'.vertex h.1 he))

namespace Apex

open Chord

variable {j k : ℕ}

theorem not_centred (hj : 8 < j) : ¬CentredEllipse (config j) 1 := by
  rintro ⟨F,hF,h⟩
  have hc := base_card (show 0 < j by omega)
  have h0 : 5 ≤ ((base j).erase 1).card := by
    rw [card_erase_of_mem (one_base (by omega))]
    split at hc <;> omega
  have he := fixed_centre F h0
    (fun z hz => base_unit (by omega) z (mem_erase.mp hz).2)
    (fun z hz => h z (mem_insert_of_mem (mem_erase.mp hz).2) (mem_erase.mp hz).1)
  exact zero_ne_one (F.injective (he.trans hF.symm))

theorem fixed (hj : 8 < j) (hk : 8 < k) (he : (config j).image F = config k) : F 0 = 0 := by
  let S := (base j).erase (F.symm (point k))
  have hs : 5 ≤ S.card := by
    have hc := base_card (show 0 < j by omega)
    have ht : (base j).card-1 ≤ S.card := pred_card_le_card_erase
    split at hc <;> omega
  apply fixed_centre F hs (fun x hx => base_unit (by omega) _ (mem_erase.mp hx).2)
  intro x hx
  have hm : F x ∈ config k := he ▸ mem_image_of_mem F
    (show x ∈ config j from mem_insert_of_mem (mem_erase.mp hx).2)
  apply base_unit (j := k) (by omega)
  exact (mem_insert.mp hm).resolve_left (fun h => (mem_erase.mp hx).1 (by rw [← h]; simp))

theorem free_odd (hj : 8 < j) (ho : Odd j) : AntipodeFree (config j) := by
  intro x hx hn
  have h0 := outside hj
  rcases mem_insert.mp hx with h|h
  · subst x
    rcases mem_insert.mp hn with he|he
    · exact norm_pos_iff.mp (zero_lt_one.trans h0) (neg_eq_self.mp he)
    have := base_unit ho.pos _ he
    rw [norm_neg] at this
    exact h0.ne' this
  rcases mem_insert.mp hn with he|he
  · rw [← he,norm_neg,base_unit ho.pos _ h] at h0
    exact h0.false
  exact Pentagon.roots_free ho _ (mem_erase.mp h).2 (mem_erase.mp he).2

theorem different (hj : 8 < j) (hk : 8 < k) (he : Even j) (ho : Odd k) :
    affineClass (config j) ≠ affineClass (config k) := by
  intro hh
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp hh
  have h0 := fixed hj hk hF
  have hneg (x : ℂ) : F (-x) = -F x := by
    rw [affine_linear F (-x),affine_linear F x,map_neg,h0,add_zero,add_zero]
  obtain ⟨t,ht,_,_,_,ht',_⟩ := contacts hj
  have ht₁ := base_unit (by omega) t ht
  have htne : t ≠ 1 := by
    intro h
    rw [contact ht₁,h,proj,one_re,div_eq_iff (height_bounds hj).1.ne',one_mul] at ht'
    exact (height_bounds hj).2.1.ne' ht'
  have ht' : -t ∈ base j := by
    refine mem_erase.mpr ⟨neg_injective.ne htne,?_⟩
    rw [mem_roots (by omega),he.neg_pow]
    exact (mem_roots (by omega)).mp (mem_erase.mp ht).2
  have hm : ∀ y ∈ base j, F y ∈ config k := fun _ h => hF ▸ mem_image_of_mem F
    (show _ ∈ config j from mem_insert_of_mem h)
  exact free_odd hk ho _ (hm t ht) (by rw [← hneg]; exact hm _ ht')

end Apex

end Directions
