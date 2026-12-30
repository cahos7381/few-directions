/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfMissing

/-!
# No affine polygon contains more than one layer of the algebraic examples
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
open LinearBound Symmetry Literal

variable {k h d B : ℕ} {p z : ℂ} {P Y : Finset ℂ} {F : PlaneMap}

def MaxPolygon (P : Finset ℂ) (h : ℕ) : Prop :=
  (∀ (F : PlaneMap) (d : ℕ), 0<d → ∀ Y⊆P, Y.image F ⊆ roots d → Y.card≤h) ∧
  ∃ (F : PlaneMap) (Y : Finset ℂ), Y⊆P ∧ Y.image F = roots h

theorem Full.polygon (f : Full h z) (v : Wheel.Valid h p) (hh : 9≤h)
    (hz : ∀ r : ℕ, 0<r → z^r≠1) (hd : 0<d) (hs : Y⊆figure h z p)
    (he : Y.image F ⊆ roots d) : Y.card≤h := by
  by_contra! hn
  have hm : Y \ pair h z ⊆ {0,-p,p} := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    have hu := mem_figure.mp (hs hx)
    simp only [mem_insert,mem_singleton]
    exact hu.imp id (fun q => q.imp id (fun t => t.resolve_right hx'))
  have hc : 7 ≤ (Y∩pair h z).card := by
    have hk : (Y \ pair h z).card ≤ 3 :=
      (card_le_card hm).trans ((card_insert_le ..).trans (Nat.succ_le_succ card_le_two))
    have := card_sdiff_add_card_inter Y (pair h z)
    omega
  have hi := pole_iso (F:=F) (p:=0) inter_subset_left hc
    (fun _ ht => f.unit _ (mem_inter.mp ht).2)
    (fun _ h => Or.inr (Or.inr (roots_unit hd (he h)))) rfl
  have hu : Y⊆pair h z := by
    intro x hx
    have h : ‖x‖=1 := (hi.norm x).symm.trans (roots_unit hd (he (mem_image_of_mem _ hx)))
    rcases mem_figure.mp (hs hx) with rfl|rfl|rfl|ht
    · exact (unit_ne h rfl).elim
    · exact (v.off (by rwa [←norm_neg])).elim
    · exact (v.off h).elim
    exact ht
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
    (show (Directions.layer h z).card < Y.card by rwa [card_layer f.pos f.nz])
  obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card
    (show (roots h).card < Y.card by rwa [card_roots f.pos])
  have hx'' := (mem_roots f.pos).mp ((mem_union.mp (hu hx)).resolve_right hx')
  have hy'' := (mem_layer f.pos f.nz).mp ((mem_union.mp (hu hy)).resolve_left hy')
  have ht : (F x)^d=(F y)^d := ((mem_roots hd).mp (he (mem_image_of_mem _ hx))).trans
    ((mem_roots hd).mp (he (mem_image_of_mem _ hy))).symm
  have hn' : F 1≠0 := hi.zero ▸ F.injective.ne one_ne_zero
  have he' : x^d=y^d := by
    rcases hi.form with h|h
    · have hf (a) := (congrArg (fun L : PlaneMap => L a) h).trans (rotation_apply hn' a)
      rw [hf x,hf y,mul_pow,mul_pow] at ht
      exact mul_left_cancel₀ (pow_ne_zero d hn') ht
    have hf (a) := (congrArg (fun L : PlaneMap => L a) h).trans (reflection_apply hn' a)
    rw [hf x,hf y,mul_pow,mul_pow] at ht
    simpa using congrArg (starRingEnd ℂ) (mul_left_cancel₀ (pow_ne_zero d hn') ht)
  apply hz (h*d) (mul_pos f.pos hd)
  rw [pow_mul,←hy'',←pow_mul,mul_comm,pow_mul,←he',←pow_mul,mul_comm,pow_mul,hx'',one_pow]

theorem full_subset (f : Full h z) (hz : ∀ r : ℕ, 0<r → z^r≠1) :
    Directions.layer h z ⊆ (Trim.figure (pair h z) p).erase 1 := by
  intro x hx
  have hm := (mem_layer f.pos f.nz).mp hx
  exact mem_erase.mpr ⟨fun e => hz h f.pos (hm.symm.trans (by rw [e,one_pow])),
    mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hx))⟩

theorem Full.maximum (f : Full h z) (v : Wheel.Valid h p) (hh : 9≤h)
    (hz : ∀ r : ℕ, 0<r → z^r≠1) (hs : P⊆figure h z p)
    (ha : Directions.layer h z ⊆ P) : MaxPolygon P h := by
  refine ⟨fun _ _ hd _ hy he => f.polygon v hh hz hd (hy.trans hs) he,
    (rotation z).symm,_,ha,?_⟩
  have he : Directions.layer h z = (roots h).image (rotation z) :=
    image_congr (fun x _ => (rotation_apply f.nz x).symm)
  rw [he,image_affine_symm]

end HalfFan

end Directions.BandGap.Lift

