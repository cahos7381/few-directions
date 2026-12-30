/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfFigure
public import Directions.NearMinimum.PoleIso

/-!
# Why a two-layer wheel cannot be re-normalized to a single layer
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
open LinearBound Symmetry

variable {P A : Finset ℂ} {h : ℕ} {z p : ℂ}

structure Obstruction (P : Finset ℂ) : Prop where
  conic : ∀ Y⊆P, OnConic Y → Y.card+2 ≤ P.card
  layer : ∀ (F : PlaneMap) (A : Finset ℂ) (d : ℕ), 0<d → OneLayer A d →
    ¬ Principal (P.image F) A (fun x => ‖x‖=1) 2

theorem Obstruction.not_fewer (s : Obstruction P) : ¬ Fewer P 1 := by
  rintro ⟨F,q,A,g⟩
  have ht := s.conic _ ((image_mono F.symm g.sub).trans (image_affine_symm _ _).le)
    (g.conic.image_affine F.symm)
  rw [card_image_of_injective _ F.symm.injective] at ht
  have hg := g.bound
  rw [card_image_of_injective _ F.injective] at hg
  omega

theorem Obstruction.not_shape (s : Obstruction P) (F : PlaneMap) (A : Finset ℂ) (d : ℕ) (p : ℂ) :
    ¬ Wheel.Shape (P.image F) A d p :=
  fun g => s.layer F A d g.pos g.regular g.main

theorem Obstruction.not_single (s : Obstruction P) (F : PlaneMap) (A : Finset ℂ) (d : ℕ) :
    ¬ Single (P.image F) A 1 d :=
  fun g => s.layer F A d g.pos g.layer g.core

theorem Obstruction.not_standard (s : Obstruction P) (F : PlaneMap) (q : ℂ → Prop) (hq : Standard q) :
    ¬ ∀ x∈P, F x=0 ∨ q (F x) := by
  intro h
  let Y := P.erase (F.symm 0)
  have hu : ∀ y∈Y.image F, q y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hn,hx⟩ := mem_erase.mp hx
    exact (h x hx).resolve_left (fun e => hn (F.injective (e.trans (F.apply_symm_apply _).symm)))
  have he := (hq.conic hu).image_affine F.symm
  rw [image_affine_symm] at he
  have hb := s.conic _ (erase_subset ..) he
  change Y.card+2 ≤ P.card at hb
  have hc : P.card-1 ≤ Y.card := pred_card_le_card_erase
  omega

theorem Full.obstruction (f : Full h z) (v : Wheel.Valid h p) (hz : z^(3*h)≠1)
    (hs : pair h z ⊆ P) (ht : P ⊆ figure h z p) (hc : 2*h+2 ≤ P.card) :
    Obstruction P := by
  refine ⟨fun Y hy he => by have := f.largest v (hy.trans ht) he;omega,?_⟩
  intro F A d hd ha g
  have he := g.dominates (image_mono F hs) ((CapSharp.circle f.unit).image_affine F)
    (by rw [card_image_of_injective _ F.injective,f.size];have := f.big;omega)
  have hu := f.largest v (((image_mono F.symm g.sub).trans (image_affine_symm _ _).le).trans ht)
    (g.conic.image_affine F.symm)
  rw [card_image_of_injective _ F.symm.injective] at hu
  have he' : (pair h z).image F=A := eq_of_subset_of_card_le he
    (by rwa [card_image_of_injective _ F.injective,f.size])
  have hd' := ha.card hd
  rw [←he',card_codes_affine,f.count] at hd'
  have hi := pole_iso (p:=0) (Subset.refl (pair h z)) (by rw [f.size];have := f.big;omega)
    f.unit (fun _ h => Or.inr (Or.inr (g.onCurve _ h))) he'
  have hn : F 1≠0 := hi.zero ▸ F.injective.ne one_ne_zero
  have h₁ : F 1 ∈ roots d := ha.sub (he (mem_image_of_mem _
    (mem_union_left _ (one_mem_roots f.pos))))
  have h₂ : F z ∈ roots d := ha.sub (he (mem_image_of_mem _ (f.mem.mpr (Or.inr rfl))))
  have ha' : (F 1)^d=1 := (mem_roots hd).mp h₁
  have hb' : (F z)^d=1 := (mem_roots hd).mp h₂
  apply hz
  rw [hd']
  rcases hi.form with h|h
  · have hf := (congrArg (fun L : PlaneMap => L z) h).trans (rotation_apply hn z)
    rwa [hf,mul_pow,ha',one_mul] at hb'
  have hf := (congrArg (fun L : PlaneMap => L z) h).trans (reflection_apply hn z)
  rw [hf,mul_pow,ha',one_mul] at hb'
  simpa using congrArg (starRingEnd ℂ) hb'

end HalfFan

end Directions.BandGap.Lift

