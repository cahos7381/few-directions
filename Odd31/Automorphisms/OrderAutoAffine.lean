/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Automorphisms.OrderAutoCount

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Symmetry

open Atlas Directions.Critical.System OrderTypes

variable {P Q : Finset ℂ} {k : ℤ} {a b c : ℂ} {f : ℂ → ℂ}
  {F G : PlaneMap} {r s : ℕ}

/-- Orientation of the linear part. -/
def parity (F : PlaneMap) : ℤ := signReal (Moment.multiplier F.linear.toAffineEquiv)

theorem delta (F : PlaneMap) (x y : ℂ) : F x - F y = F.linear (x-y) := by
  rw [affine_linear F x, affine_linear F y, map_sub, add_sub_add_right_eq_sub]

theorem parity_sq (F : PlaneMap) : parity F * parity F = 1 := by
  have h := Moment.multiplier_ne (F:=F.linear.toAffineEquiv) (map_zero F.linear)
  unfold parity
  rcases h.lt_or_gt with h|h
  · rw [signReal_neg.mpr h];decide
  rw [signReal_pos.mpr h];decide

theorem parity_zero (h : F 0=0) : parity F = signReal (det (F 1) (F Complex.I)) := by
  have he : F.linear.toAffineEquiv = F := by
    ext z
    change F.linear z = F z
    rw [affine_linear F z,h,add_zero]
  rw [parity,he,Moment.multiplier]

theorem chord (F : PlaneMap) (a b c d : ℂ) :
    signReal (det (F b-F a) (F d-F c)) = parity F * signReal (det (b-a) (d-c)) := by
  rw [delta,delta]
  let G : PlaneMap := F.linear.toAffineEquiv
  have hz : G 0 = 0 := map_zero F.linear
  change signReal (det (G (b-a)) (G (d-c))) = signReal (Moment.multiplier G) * _
  rw [Moment.affine_det hz,sign_mul]

theorem plane (h : P.image F = Q) : Signed P Q F (parity F) := by
  refine ⟨F.injective.injOn,h,parity_sq _,?_⟩
  intro x _ y _ z _
  rw [turn,turn,chord,←mul_assoc,parity_sq,one_mul]

theorem Signed.inverse (h : Signed P Q F k) : Signed Q P F.symm k := by
  refine ⟨F.symm.injective.injOn,?_,h.unit,?_⟩
  · rw [←h.image,image_image]
    simp [Function.comp_def]
  intro x hx y hy z hz
  obtain ⟨x,hX,rfl⟩ := h.oriented.onto hx
  obtain ⟨y,hY,rfl⟩ := h.oriented.onto hy
  obtain ⟨z,hZ,rfl⟩ := h.oriented.onto hz
  simpa only [AffineEquiv.symm_apply_apply] using h.reverse hX hY hZ

theorem Rigid.image (h : Rigid P) (he : P.image F=Q) : Rigid Q := by
  intro k f hf
  have j := plane he
  obtain ⟨A,hA⟩ := h ((j.comp hf).comp j.inverse)
  refine ⟨(F.symm.trans A).trans F,?_⟩
  intro x hx
  obtain ⟨x,hX,rfl⟩ := j.oriented.onto hx
  have ht := congrArg F (hA x hX)
  simpa only [AffineEquiv.trans_apply,Function.comp_apply,AffineEquiv.apply_symm_apply,
    AffineEquiv.symm_apply_apply] using ht

theorem Profile.image (h : Profile P r s) (he : P.image F=Q) : Profile Q r s := by
  have ho := sameOrder_image P F
  rw [he] at ho
  exact ⟨h.rigid.image he,(count_same ho 1).symm.trans h.rotations,
    (count_same ho (-1)).symm.trans h.reflections⟩

theorem basis (a b c z : ℂ) :
    turn a b c • (z-a) = turn a z c • (b-a) + turn a b z • (c-a) := by
  apply Complex.ext <;> simp only [turn,det,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring

theorem affine_ext (hc : Critical P) (h : ∀ x ∈ P, F x=G x) : F=G := by
  obtain ⟨a,ha,_⟩ := off hc zero_ne_one
  obtain ⟨b,hb,hb'⟩ := off hc (show a≠a+1 by simp)
  have hn : a ≠ b := by rintro rfl;simp [turn,det] at hb'
  obtain ⟨c,hc',ht⟩ := off hc hn
  ext z
  have hx (A : PlaneMap) :
      turn a b c • (A z-A a) = turn a z c • (A b-A a) + turn a b z • (A c-A a) := by
    rw [delta,delta,delta,←map_smul,←map_smul,←map_smul,←map_add,basis]
  have he := hx F
  rw [h a ha,h b hb,h c hc',←hx G] at he
  exact sub_left_inj.mp (smul_right_injective ℂ ht he)

theorem Rigid.unique (h : Rigid P) (hc : Critical P) (hf : Oriented P P f) :
    ∃! F : PlaneMap, P.image F=P ∧ ∀ x ∈ P, f x=F x := by
  obtain ⟨hi,he,k,hk,hs⟩ := hf
  obtain ⟨F,hF⟩ := h (f:=f) (k:=k) ⟨hi,he,hk,hs⟩
  refine ⟨F,⟨(Finset.image_congr hF).symm.trans he,hF⟩,?_⟩
  intro G hG
  exact affine_ext hc (fun x hx => (hG.2 x hx).symm.trans (hF x hx))

end Symmetry

end Directions.Critical
