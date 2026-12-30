/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfTwentyThree

/-!
# Removing points of a diameter while preserving the two-layer obstruction
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
open LinearBound Symmetry _root_.Directions.Chord

open scoped ComplexConjugate
variable {h : ℕ} {z p : ℂ} {P X : Finset ℂ}

namespace Full

theorem poles (f : Full h z) (v : Wheel.Valid h p) (hs : P ⊆ figure h z p)
    (hn : 2*h+1 ≤ P.card) (hp : p∈P) (hm : -p∈P) (hx : -1∈P) (hy : z∈P)
    (hz : ∀ r : ℕ, 0<r → z^r≠1) : Obstruction P := by
  constructor
  · intro Y ht he
    by_contra! ha
    have hu := f.unique v (ht.trans hs) he (by omega)
    have hb : Trim.figure (pair h z) p ⊆ P := insert_subset hm (insert_subset hp (hu ▸ ht))
    have hc := card_le_card hb
    rw [Trim.size f.unit v.nz v.off,f.size] at hc
    rw [hu,f.size] at ha
    omega
  intro F A d hd ha g
  let T := P ∩ pair h z
  have hb : P \ pair h z ⊆ {0,-p,p} := by
    intro x h
    obtain ⟨h,h'⟩ := mem_sdiff.mp h
    have hx := mem_figure.mp (hs h)
    simp only [mem_insert,mem_singleton]
    exact hx.imp id (fun q => q.imp id (fun t => t.resolve_right h'))
  have ht : 8 ≤ T.card := by
    have hh : (P \ pair h z).card ≤ 3 :=
      (card_le_card hb).trans ((card_insert_le ..).trans (Nat.succ_le_succ card_le_two))
    have := card_sdiff_add_card_inter P (pair h z)
    have := f.big
    unfold T;omega
  have hu : Phase.UnitSet T := fun _ ht => f.unit _ (mem_inter.mp ht).2
  have he := g.dominates (image_mono F (show T⊆P from inter_subset_left))
    ((CapSharp.circle hu).image_affine F) (by rw [card_image_of_injective _ F.injective];omega)
  have hi := pole_iso (F:=F) (p:=0) (Subset.refl T) (by omega) hu
    (fun _ h => Or.inr (Or.inr (g.onCurve _ (he h)))) rfl
  have hx' : -1∈T := mem_inter.mpr ⟨hx,mem_union_left _
    (Moving.neg_root f.pos f.even (one_mem_roots f.pos))⟩
  have hy' : z∈T := mem_inter.mpr ⟨hy,f.mem.mpr (Or.inr rfl)⟩
  have h₁ := (mem_roots hd).mp (ha.sub (he (mem_image_of_mem _ hx')))
  have h₂ := (mem_roots hd).mp (ha.sub (he (mem_image_of_mem _ hy')))
  have h₃ : (F 1)^(2*d)=1 := by
    rw [hi.neg] at h₁
    have h₄ : (-F 1)^(2*d)=1 := by rw [mul_comm,pow_mul,h₁,one_pow]
    rwa [(even_two_mul _).neg_pow] at h₄
  have h₄ : (F z)^(2*d)=1 := by rw [mul_comm,pow_mul,h₂,one_pow]
  have hn' : F 1≠0 := hi.zero ▸ F.injective.ne one_ne_zero
  apply hz (2*d) (by omega)
  rcases hi.form with h|h
  · have hf := (congrArg (fun L : PlaneMap => L z) h).trans (rotation_apply hn' z)
    rwa [hf,mul_pow,h₃,one_mul] at h₄
  have hf := (congrArg (fun L : PlaneMap => L z) h).trans (reflection_apply hn' z)
  rw [hf,mul_pow,h₃,one_mul] at h₄
  simpa using congrArg (starRingEnd ℂ) h₄

theorem cap_three (f : Full h z) (v : Wheel.Valid h p) (hr : conj p=p) :
    LineBound ((Trim.figure (pair h z) p).erase 1) 3 := by
  intro X hs he
  by_contra! hl
  have hm : (X ∩ pair h z).card ≤ 2 :=
    (LineBound.of_general f.unit.general) _ inter_subset_right
      (he.subset (coe_subset.mpr inter_subset_left))
  have ht : X \ pair h z ⊆ {-p,p} := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    rw [mem_insert,mem_singleton]
    exact (Trim.mem.mp (mem_erase.mp (hs hx)).2).imp id (fun h => h.resolve_right hn)
  have hc := card_sdiff_add_card_inter X (pair h z)
  have hh := (card_le_card ht).trans card_le_two
  have hu : X \ pair h z = {-p,p} :=
    eq_of_subset_of_card_le ht (card_le_two.trans (by omega))
  have hp : p∈X := (mem_sdiff.mp (show p∈X \ pair h z by rw [hu];simp)).1
  have hq : -p∈X := (mem_sdiff.mp (show -p∈X \ pair h z by rw [hu];simp)).1
  have hx : X ∩ pair h z ⊆ {-1} := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    have hne : p≠ -p := fun e => v.nz (neg_eq_self.mp e.symm)
    have hnx : p≠x := fun e => v.off (e.symm ▸ f.unit _ hy)
    have hj : Collinear ℝ ({p,-p,x} : Set ℂ) := by
      apply he.subset
      intro t ht
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
      rcases ht with rfl|rfl|rfl <;> assumption
    have hd := ((collinear_iff_code hne hnx).mp hj).symm.trans (pole_code v.nz)
    have hs' := Wheel.axis_vertex v.nz (f.unit _ hy) v.off hd
    rw [code,hr,div_self v.nz] at hs'
    exact mem_singleton.mpr ((sq_eq_one_iff.mp hs').resolve_left (mem_erase.mp (hs hx)).1)
  have := card_le_card hx
  rw [card_singleton] at this
  omega

end Full
end HalfFan

end Directions.BandGap.Lift

