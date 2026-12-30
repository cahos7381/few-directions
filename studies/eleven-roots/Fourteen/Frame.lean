/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Arm

/-!
# Moving an ordered triple by a symmetry
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen.Packing

open _root_.Fourteen.Torsion Chord

variable {i j : Fin 5} {r : Fin 4} {w : ℂ} {S : Finset ℕ} {U : Finset ℂ}
  {F : Form} {x y z : ℕ}

theorem witnessed (hw : IsPrimitiveRoot w 60)
    (ho : ok (pin i r) (mate i r) x y z = true) :
    ∃ f : ℂ → ℂ, Action (model w i) f ∧ f (w^pin i r) = w^x ∧
      f (w^rev (pin i r)) = w^y ∧ f (w^mate i r) = w^z := by
  let j := partner (radius w i)
  have h := action_chord hw i
  have l := action_inv hw i
  have hj : j (w^pin i r) = w^mate i r := mate_eq hw i r
  have hm : j (w^mate i r) = w^pin i r := by
    rw [← hj]
    exact h.twice hw _ (pin_model w i r)
  have hp : (w^pin i r)⁻¹ = w^rev (pin i r) :=
    phase_inv hw (labels_range i _ (pin_mem i r))
  have hh : (w^mate i r)⁻¹ = w^rev (mate i r) :=
    phase_inv hw (show mate i r < 60 from Nat.mod_lt _ (by decide))
  have hr : j (w^rev (pin i r)) = w^rev (mate i r) := by
    rw [← hp,← hh,← hj]
    exact h.commutes hw l _ (pin_model w i r)
  simp only [ok,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ho
  rcases ho with ((⟨⟨rfl,rfl⟩,rfl⟩|⟨⟨rfl,rfl⟩,rfl⟩)|⟨⟨rfl,rfl⟩,rfl⟩)|⟨⟨rfl,rfl⟩,rfl⟩
  · exact ⟨id,(symmetries hw).mpr (Or.inl fun _ _ => rfl),rfl,rfl,rfl⟩
  · exact ⟨_,l,hp,by rw [← hp,inv_inv],hh⟩
  · exact ⟨j,h,hj,hr,hm⟩
  refine ⟨fun t => (j t)⁻¹,l.comp h,?_,?_,?_⟩ <;> dsimp only
  · rw [hj,hh]
  · rw [hr,← hh,inv_inv]
  rw [hm,hp]

theorem move_block (hw : IsPrimitiveRoot w 60) (hr : r ≠ 0)
    {n : ℕ} (hn : n ∈ block i r) :
    ∃ f : ℂ → ℂ, Action (model w i) f ∧ f (w^rev (mate i r)) = w^n := by
  have hd := arm_data i r hr
  have h (k : ℕ) (hk : k ∈ block i r) :
      relates (model w i) (w^pin i r) (w^k) :=
    (erase_projective (model_extremal hw i) (pin_model w i r)
      (mem_image_of_mem _ (hd.1 hk))).mp ((deletion_block hw r (hd.1 hk)).mpr hk)
  obtain ⟨f,hf,he⟩ := h _ hd.2.2.1
  obtain ⟨g,hg,hg'⟩ := h _ hn
  refine ⟨_,hg.comp hf,?_⟩
  rw [Function.comp_apply,← he,hf.twice hw _ (pin_model w i r),hg']

theorem frame (hw : IsPrimitiveRoot w 60) (hu : U ⊆ model w i) (hc : 10 ≤ U.card) :
    ∃ (r : Fin 4) (f : ℂ → ℂ), r ≠ 0 ∧ Action (model w i) f ∧
      ∀ t ∈ arm i r, f (w^t) ∈ U := by
  obtain ⟨r,hr,n,hn,hn'⟩ := large_block (pre_subset w i U) (hc.trans (pre_big hu))
  obtain ⟨f,hf,h⟩ := move_block hw hr hn
  refine ⟨r,f,hr,hf,?_⟩
  intro t ht
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := arm_data i r hr
  have hs := h₂ ht
  have hl : Projective (deletion w i r) ((model w i).erase (w^t)) :=
    (deletion_block hw r (h₁ hs)).mpr hs
  have hm := mem_image_of_mem (fun k => w^k) (h₁ hs)
  obtain ⟨k,hk,hk'⟩ := mem_image.mp (hf.closed _ hm)
  have hb := (deletion_block hw r hk).mp (hl.trans ((erase_projective (model_extremal hw i)
    hm (mem_image_of_mem _ hk)).mpr ⟨f,hf,hk'.symm⟩))
  have he : k ≠ n := by
    rintro rfl
    have eq := hf.inj hm (mem_image_of_mem _ (h₁ h₃)) (hk'.symm.trans h.symm)
    exact h₄ ((hw.pow_inj (labels_range _ _ (h₁ hs)) (labels_range _ _ (h₁ h₃)) eq) ▸ ht)
  exact hk' ▸ (mem_filter.mp (hn' k hb he)).2

end Fourteen.Packing
