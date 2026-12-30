module

public import Lift30.Background.Rigidity.FlankRows

/-!
# All targets strictly below the ceiling in every admissible order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Flank

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
theorem one_high (ht : 2≤t) (hl : 2*t-1≤m) (hu : m≤3*t-3) (hN : m≤N)
    (hg : IsPrimitiveRoot g N) : Has g N (t+1) m t := by
  let b := m+1-t
  have hb : t≤b := by unfold b;omega
  have hd : b+t-1=m := by unfold b;omega
  have hv : insert b (range t)⊆range N := insert_subset_iff.mpr
    ⟨mem_range.mpr (by omega),range_mono (by omega)⟩
  obtain ⟨hs,hv',he⟩ := bounded (by omega) hg hv
  rw [one_row ht hb (by omega),hd,interval_size hg hN] at he
  refine ⟨_,hv',image_mono _ (subset_insert ..),?_,he⟩
  rw [hs,card_insert_of_notMem (by simp [hb]),card_range]

theorem two_high (ht : 3≤t) (hl : 3*t≤m) (hu : m≤4*t-3) (hN : m≤N)
    (hg : IsPrimitiveRoot g N) : Has g N (t+2) m t := by
  obtain ⟨b,hb,hb',hc,he⟩ : ∃ b, t≤b ∧ b≤2*t-2 ∧ b+t+t-1≤N ∧
      (if b+(b+t)≤N then b+t+t else b+t+t-1)=m := by
    by_cases h : 2*m≤N+3*t
    · exact ⟨m-2*t,by omega,by omega,by omega,by split <;> omega⟩
    exact ⟨m+1-2*t,by omega,by omega,by omega,by split <;> omega⟩
  obtain ⟨hs,hv,-⟩ := bounded (by omega) hg (inside (by omega : b<b+t) (by omega) hb)
  refine ⟨_,hv,image_mono _ ((subset_insert ..).trans (subset_insert ..)),?_,?_⟩
  · rw [hs,size hb (by omega)]
  exact (two_count (by omega) hb hb' (by omega) le_rfl hc hg).trans he

theorem below (ht : 3≤t) (hl : 2*t+1≤m) (hu : m≤4*t-3) (hN : m≤N)
    (hg : IsPrimitiveRoot g N) : Has g N (t+2) m t := by
  rcases le_total (3*t) m with h|h
  · exact two_high ht h hu hN hg
  obtain ⟨S,hs,ha,hc,hm⟩ := one_high (by omega : 2≤t+1) (by omega) (by omega) hN hg
  exact ⟨S,hs,(image_mono _ (range_mono (by omega : t≤t+1))).trans ha,hc,hm⟩

theorem more_vertices (ht : k≤t) (h : Has g N n m t) : Has g N n m k := by
  obtain ⟨S,hs,ha,hc,hm⟩ := h
  exact ⟨S,hs,(image_mono _ (range_mono ht)).trans ha,hc,hm⟩

end Turn.Flank

end Directions
