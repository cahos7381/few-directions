/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.NearOne
public import Lift30.Background.Orders.LayerClassMotion

/-!
# Recovering the missing layer from an affine equivalence
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {p c b : ℂ} {k j l : ℕ}

open Turn Turn.Margin Turn.Rim Turn.Petals Turn.Wheel Turn.Neck Turn.Shapes
open scoped ComplexConjugate

variable {i : ℕ}

theorem Paired.erase (h : Paired P c) (hz : z∈P) : Repairs (P.erase z) z :=
  ⟨notMem_erase _ _,c,by rw [insert_erase hz];exact h⟩

theorem Repairs.affine (h : Repairs P z) (F : PlaneMap) : Repairs (P.image F) (F z) := by
  obtain ⟨hz,c,hc⟩ := h
  refine ⟨?_,F c+F 0,?_⟩
  · intro hm
    obtain ⟨x,hx,he⟩ := mem_image.mp hm
    exact hz (F.injective he ▸ hx)
  rw [←image_insert]
  exact hc.image F

theorem Paired.erase_iff (hp : Paired P c) (hq : Paired Q b) (hx : x∈P) (hy : y∈Q)
    (hg : General Q) (hn : 6≤Q.card) :
    affineClass (P.erase x)=affineClass (Q.erase y) ↔
      ∃ F : PlaneMap, P.image F=Q ∧ F x=y := by
  rw [affineClass_eq_iff]
  constructor
  · rintro ⟨F,hF⟩
    have hr := (hp.erase hx).affine F
    rw [hF] at hr
    have he := hr.unique (hq.erase hy) (hg.mono (erase_subset ..))
      (by rw [card_erase_of_mem hy];omega)
    refine ⟨F,?_,he⟩
    rw [←insert_erase hx,image_insert,hF,he,insert_erase hy]
  rintro ⟨F,hF,he⟩
  exact ⟨F,by rw [image_erase F.injective,hF,he]⟩

theorem stack_paired (h : Stack g t q) (he : Even t) : Paired (layers g t q) 0 := by
  intro x hx
  rw [zero_sub]
  refine ⟨?_,fun he => unit_ne (h.model.unit _ hx) (neg_eq_self.mp he)⟩
  rw [layer_index h.pos h.nonzero,he.neg_pow]
  exact (layer_index h.pos h.nonzero).mp hx

theorem stack_card_six (h : Stack g t q) : 6≤(layers g t q).card := by
  have := h.depth
  have := Nat.mul_le_mul_right t h.width
  rw [h.size]
  omega

theorem stack_general (h : Stack g t q) : General (layers g t q) := by
  apply OnEllipse.general
  exact ⟨AffineEquiv.refl ℝ ℂ, h.model.unit⟩

theorem stack_map_iff (h : Stack g t q) (he : Even t) (hx : x∈layers g t q)
    (hy : y∈layers g t q) :
    affineClass ((layers g t q).erase x)=affineClass ((layers g t q).erase y) ↔
      ∃ F∈motions g t q, F x=y := by
  rw [(stack_paired h he).erase_iff (stack_paired h he) hx hy (stack_general h)
    (stack_card_six h)]
  refine exists_congr fun F => ?_
  change (F∈automorphisms (layers g t q) ∧ F x=y) ↔ _
  rw [h.actions]
  rfl

theorem stack_rotate (h : Stack g t q)
    (hx : x∈layers g t q) (hy : y∈layers g t q) (he : x^t=y^t) :
    affineClass ((layers g t q).erase x)=affineClass ((layers g t q).erase y) := by
  have hx' := unit_ne (h.model.unit _ hx)
  have hy' := unit_ne (h.model.unit _ hy)
  have hn := div_ne_zero hy' hx'
  have hv : y/x∈roots t := (mem_roots h.pos).mpr
    (by rw [div_pow,he,div_self (pow_ne_zero _ hy')])
  have hm := h.rotation.mpr hv
  rw [shift_rotate hn] at hm
  rw [affineClass_eq_iff]
  exact ⟨Symmetry.rotation (y/x),by rw [image_erase (Symmetry.rotation (y/x)).injective,hm,
    Symmetry.rotation_apply hn,div_mul_cancel₀ _ hx']⟩

theorem stack_reverse (h : Stack g t q)
    (hx : x∈layers g t q) (hy : y∈layers g t q) (he : x^t*y^t=(g^t)^(q-1)) :
    affineClass ((layers g t q).erase x)=affineClass ((layers g t q).erase y) := by
  let F := Symmetry.reflection (g^(q-1))
  have hn := pow_ne_zero (q-1) h.nonzero
  have hf : (layers g t q).image F=layers g t q :=
    (shift_reflect h.model.unit hn).symm.trans h.reflect
  have hx' : F x∈layers g t q := hf ▸ mem_image_of_mem F hx
  have he' : (F x)^t=y^t := by
    have hx₀ := pow_ne_zero t (unit_ne (h.model.unit _ hx))
    unfold F
    rw [Symmetry.reflection_apply hn,←Complex.inv_eq_conj (h.model.unit _ hx),
      mul_pow,inv_pow,←pow_mul,mul_comm (q-1),pow_mul,←he,mul_comm (x^t),mul_assoc,
      mul_inv_cancel₀ hx₀,mul_one]
  refine Eq.trans ?_ (stack_rotate h hx' hy he')
  rw [affineClass_eq_iff]
  exact ⟨F,by rw [image_erase F.injective,hf]⟩

theorem stack_motion (h : Stack g t q) (hx : x∈layers g t q)
    (hm : F∈motions g t q) : x^t=(F x)^t ∨ x^t*(F x)^t=(g^t)^(q-1) := by
  rcases mem_union.mp hm with h₁|h₂
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp h₁
    left
    rw [Symmetry.rotation_apply (unit_ne (roots_unit h.pos hw)),mul_pow,
      (mem_roots h.pos).mp hw,one_mul]
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h₂
  right
  have hx₀ := pow_ne_zero t (unit_ne (h.model.unit _ hx))
  have hn := mul_ne_zero (unit_ne (roots_unit h.pos hw)) (pow_ne_zero (q-1) h.nonzero)
  rw [Symmetry.reflection_apply hn,←Complex.inv_eq_conj (h.model.unit _ hx),mul_pow,
    mul_pow,(mem_roots h.pos).mp hw,one_mul,inv_pow,←pow_mul,mul_comm (q-1),pow_mul,
    mul_left_comm,mul_inv_cancel₀ hx₀,mul_one]

theorem stack_erased (h : Stack g t q) (he : Even t)
    (hi : i<q) (hj : j<q) (hx : x^t=(g^t)^i) (hy : y^t=(g^t)^j) :
    affineClass ((layers g t q).erase x)=affineClass ((layers g t q).erase y) ↔
      i=j ∨ i+j+1=q := by
  have hx' := (layer_index h.pos h.nonzero).mpr ⟨_,hi,hx⟩
  have hy' := (layer_index h.pos h.nonzero).mpr ⟨_,hj,hy⟩
  constructor
  · intro hf
    obtain ⟨F,hF,rfl⟩ := (stack_map_iff h he hx' hy').mp hf
    have hn := pow_ne_zero t h.nonzero
    rcases stack_motion h hx' hF with h1|h2
    · rw [hx,hy] at h1
      exact .inl (h.distinct.inj hn (by omega) (by omega) h1)
    rw [hx,hy,←pow_add] at h2
    have := h.distinct.inj hn (by omega) (by omega) h2
    exact .inr (by omega)
  rintro (rfl|hij)
  · exact stack_rotate h hx' hy' (hx.trans hy.symm)
  exact stack_reverse h hx' hy' (by rw [hx,hy,←pow_add,show i+j=q-1 by omega])

end Directions.BandGap.Lift.Drop
