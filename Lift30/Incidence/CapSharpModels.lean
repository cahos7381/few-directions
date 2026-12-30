/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpCore

/-!
# Matched sharp examples with prescribed circular trace

For every permitted deficit between zero and the number of exceptional
pairs, adjoining the centre preserves the complete direction set.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound Trim
variable {P A Q : Finset ℂ} {k h δ m : ℕ} {r : ℝ}

structure Partners (P A : Finset ℂ) (k h m : ℕ) : Prop where
  uncentered : Extreme P A (k+1) h
  centered : Extreme (insert 0 P) A (k+1) h
  zero : 0 ∉ P
  full : General (both P)
  exact : Exact P A (A.card+2*k) (2*k) m
  marked : Marked (insert 0 P) A (A.card+2*k+1) (2*k+1) m
  cap : LineBound (insert 0 P) 3

theorem Growth.restrict (g : Growth (both A) Q k δ r) (hh : 0 < h)
    (he : Even h) (ha : OneLayer A h) (hr : r ≤ 1) :
    ∃ P, Extreme P A (k+1) h ∧ P ⊆ Q ∧ completed P A = Q ∧
      P.card = A.card+2*k ∧ ∀ x ∈ P, x ∉ A → ‖x‖ < r := by
  let P := A ∪ (Q \ both A)
  have hs : A ⊆ both A := subset_union_left
  have hp : A ⊆ P := subset_union_left
  have hq : P ⊆ Q := union_subset (hs.trans g.data.sub) sdiff_subset
  have hu : P \ A = Q \ both A := by
    ext x
    simp only [P,mem_sdiff,mem_union]
    have : x ∈ A → x ∈ both A := fun h => hs h
    tauto
  have hz : 0 ∉ P \ A := fun hx => g.data.zero (hq (mem_sdiff.mp hx).1)
  have h₁ : (P \ A).card = 2*k := by
    rw [hu,card_sdiff_of_subset g.data.sub,g.data.card,Nat.add_sub_cancel_left]
  have h₂ : ∀ x ∈ P, x ∉ A → ‖x‖ < r := by
    intro x hx hn
    obtain ⟨hy,hy'⟩ := mem_sdiff.mp (hu ▸ (mem_sdiff.mpr ⟨hx,hn⟩ : x ∈ P \ A) : x ∈ Q \ both A)
    exact g.small x hy hy'
  refine ⟨P,⟨hh,he,ha,hp,?_,?_,?_⟩,hq,?_,?_,h₂⟩
  · intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact ((h₂ _ hx hn).trans_le hr).ne
  · rw [hu]
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨g.data.symm _ hx,fun h => hn ((symmetric A x).mp h)⟩
  · rwa [erase_eq_of_notMem hz,Nat.add_sub_cancel]
  · rw [completed,erase_eq_of_notMem hz,hu,union_sdiff_of_subset g.data.sub]
  have := card_sdiff_add_card_eq_card hp
  omega

theorem Extreme.adjoin (g : Extreme P A (k+1) h) (hz : 0 ∉ P) :
    Extreme (insert 0 P) A (k+1) h := by
  have hn : 0 ∉ A := fun he => hz (g.sub he)
  have hi : insert 0 P \ A = insert 0 (P \ A) := by
    ext x
    simp only [mem_insert,mem_sdiff]
    by_cases hx : x=0
    · simp [hx,hn]
    simp [hx]
  refine ⟨g.pos,g.even,g.layer,g.sub.trans (subset_insert ..),?_,?_,?_⟩
  · rw [hi]
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · norm_num
    exact g.off _ hx
  · rw [hi]
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · simp
    exact mem_insert_of_mem (g.symm _ hx)
  rw [hi,erase_insert_eq_erase]
  exact g.outer

theorem partners (hh : 0 < h) (he : Even h) (ha : OneLayer A h)
    (hn : 2*k+6 ≤ A.card) (hb : imbalance A+3 ≤ A.card) (hd : δ ≤ k)
    (hm : m + δ = peak A (k+1) h) : ∃ P, Partners P A k h m := by
  have hu : Phase.UnitSet A := fun _ hx => roots_unit hh (ha.sub hx)
  have hv : Phase.UnitSet (both A) := fun _ hx => roots_unit hh (Trim.double hh he ha.sub hx)
  have hz : 0 ∉ both A := fun h => unit_ne (hv _ h) rfl
  have hs := card_le_card (show A ⊆ both A from subset_union_left)
  have ht : (both A).card ≤ (lines (both A)).card := by
    have hc := card_le_card (codes_mono (show A ⊆ both A from subset_union_left))
    have he' := card_le_card (Trim.double hh he ha.sub)
    rw [ha.card hh] at hc
    rw [card_roots hh] at he'
    rw [card_lines]
    exact he'.trans hc
  obtain ⟨r,hr,hr',hb'⟩ := disk hu hb
  obtain ⟨Q,g⟩ := grow (both_symm _) hz hv.general (by omega) ht hr hd
  obtain ⟨P,hP,hq,hq',hn',hs'⟩ := g.restrict hh he ha hr'
  have hz' : 0 ∉ P := fun h => g.data.zero (hq h)
  have hm' : (lines P).card = m := by
    rw [hP.count,hq']
    rw [hP.peak_eq,Nat.add_sub_cancel] at hm
    exact Nat.add_right_cancel (g.count.trans hm.symm)
  have hm'' : (lines (insert 0 P)).card = m := by
    rwa [card_lines,hP.invariant.2,←card_lines]
  have hg := g.general.mono hq
  refine ⟨P,hP,hP.adjoin hz',hz',?_,⟨marked_of_disk hP.sub hn' hm' rfl (by omega) hu hr' hb'
    hs',hg⟩,?_,(LineBound.of_general hg).insert_point 0⟩
  · rw [←erase_eq_of_notMem hz',←hP.restored,hq']
    exact g.general
  refine marked_of_disk (hP.sub.trans (subset_insert ..)) (by rw [card_insert_of_notMem hz',hn'])
    hm'' (by omega) (by omega) hu hr' hb' ?_
  intro x hx hn
  rcases mem_insert.mp hx with rfl|hx
  · rwa [norm_zero]
  exact hs' x hx hn

end Directions.BandGap.Lift.CapSharp
