/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfCover

/-!
# Algebraic two-layer counterexamples near the five-halves threshold
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
open LinearBound Literal

variable {k B h : ℕ} {p z : ℂ}

open scoped ComplexConjugate

theorem Full.cut (f : Full h z) (v : Wheel.Valid h p) (hr : conj p=p)
    (hz : ∀ d : ℕ, 0<d → z^d≠1) (hb : 3≤B) (hb' : B≤5) :
    ∃ P ⊆ figure h z p, P.card+2=2*h+B ∧ LineBound P B ∧ Obstruction P ∧ Directions.layer h z ⊆ P := by
  let T := Trim.figure (pair h z) p
  have ht : T ⊆ figure h z p := subset_insert ..
  have hs : pair h z ⊆ T := (subset_insert _ _).trans (subset_insert _ _)
  have hc : T.card=2*h+2 := by
    unfold T
    rw [Trim.size f.unit v.nz v.off,f.size]
  have hm : z^(3*h) ≠ 1 := hz _ (by have := f.pos;omega)
  interval_cases B
  · have h₁ := hs (mem_union_left _ (one_mem_roots f.pos))
    have he : (T.erase 1).card=2*h+1 := by rw [card_erase_of_mem h₁,hc];omega
    have hy := (erase_subset 1 T).trans ht
    refine ⟨_,hy,by omega,f.cap_three v hr,f.poles v hy he.ge ?_ ?_ ?_ ?_ hz,full_subset f hz⟩
    · exact mem_erase.mpr ⟨fun h => v.off (by rw [h,norm_one]),mem_insert_of_mem (mem_insert_self ..)⟩
    · exact mem_erase.mpr ⟨fun h => v.off (by rw [←norm_neg,h,norm_one]),mem_insert_self ..⟩
    · exact mem_erase.mpr ⟨by norm_num,hs (mem_union_left _
        (Moving.neg_root f.pos f.even (one_mem_roots f.pos)))⟩
    · exact mem_erase.mpr ⟨fun e => f.different (by rw [e,one_pow]),hs (f.mem.mpr (Or.inr rfl))⟩
  · exact ⟨_,ht,by omega,((LineBound.of_general f.unit.general).insert_point _).insert_point _,
      f.obstruction v hm hs ht hc.ge,subset_union_right.trans hs⟩
  exact ⟨_,Subset.refl _,by rw [f.total v],f.five p,
    f.obstruction v hm (hs.trans ht) (Subset.refl _) (hc.ge.trans (card_le_card ht)),subset_union_right.trans (hs.trans ht)⟩

/-- In particular, the constants in 2m + c ≤ 5n are 51 at B=3,
56 at B=4, and 61 at B=5. Neither the conic with one extra point nor
the affine regular polygon model with three exceptions covers these sets. -/
theorem boundary (hk : 0<k) (hb : 3≤B) (hb' : B≤5) :
    ∃ P : Finset ℂ, P.card+2=120*k+B ∧ LineBound P B ∧
      2*(slopes P).card+36+5*B ≤ 5*P.card ∧ Obstruction P ∧ MaxPolygon P (60*k) := by
  have hw : IsPrimitiveRoot (Apex.edge 60) 60 := Apex.edge_root (by decide)
  have f := Resonance.full hw hk
  have g := Resonance.valid hw hk
  obtain ⟨P,hs,hc,hl,ho,ha⟩ := f.cut g (Resonance.real hw) (fun _ => Resonance.non_torsion hw) hb hb'
  refine ⟨P,by omega,hl,?_,ho,f.maximum g (by omega) (fun _ => Resonance.non_torsion hw) hs ha⟩
  have hu := card_le_card (codes_mono hs)
  rw [←card_lines,←card_lines] at hu
  rw [card_slopes]
  have he := Resonance.count hw hk
  omega

theorem boundary_all (B N : ℕ) (hb : 3≤B) :
    ∃ P : Finset ℂ, N≤P.card ∧ LineBound P B ∧
      2*(slopes P).card+36+5*min B 5 ≤ 5*P.card ∧ Obstruction P := by
  obtain ⟨P,hc,hl,hm,ho,_⟩ := boundary (show 0<N+1 by omega)
    (le_min hb (show 3≤5 by decide)) (min_le_right ..)
  exact ⟨P,by omega,hl.weaken (min_le_left ..),hm,ho⟩

end HalfFan

end Directions.BandGap.Lift

