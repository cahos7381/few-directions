/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpChoose

/-!
# Retaining the line bound and the unique largest conic
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound
variable {h k d B : ℕ} {p x y : ℂ} {T P Y : Finset ℂ}

structure Packed (P : Finset ℂ) (h k B d : ℕ) : Prop where
  many : 2*k+6 ≤ h
  size : P.card = h+2*k
  zero : 0 ∉ P
  cap : LineBound P B
  centered : LineBound (insert 0 P) 3
  sub : roots h ⊆ P
  onCircle : OnConic (roots h)
  unique : ∀ Y ⊆ insert 0 P, h ≤ Y.card → OnConic Y → Y = roots h
  same : codes (insert 0 P) = codes P
  count : (lines P).card + d*k ≤ (k+1)*h

namespace Seed

theorem patch (ht : T ⊆ layer h p) (hs : Separated h T)
    (hy : Y ⊆ roots h ∪ T) (hc : Collinear ℝ (Y : Set ℂ)) :
    Y ⊆ T ∨ Y ⊆ roots h ∨ ∃ x ∈ layer h p, Y ⊆ Twin.config h x := by
  by_cases h₁ : Y ⊆ T
  · exact Or.inl h₁
  by_cases h₂ : Y ⊆ roots h
  · exact Or.inr (Or.inl h₂)
  obtain ⟨z,hz,hz'⟩ := not_subset.mp h₁
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h₂
  have hv := (mem_union.mp (hy hz)).resolve_right hz'
  have hu := (mem_union.mp (hy hx)).resolve_left hx'
  refine Or.inr (Or.inr ⟨x,ht hu,?_⟩)
  intro y hy'
  rcases mem_union.mp (hy hy') with h'|h'
  · exact Twin.sub h'
  have hh : incident h x y := by
    refine ⟨z,hv,hc.subset ?_⟩
    intro w hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl <;> assumption
  rw [Twin.mem]
  exact (hs _ hu _ h' hh).elim (fun he => Or.inr (Or.inl he)) Or.inl

theorem line_bounds (g : Seed h p B d) (ht : T ⊆ layer h p) (hs : Separated h T) :
    LineBound (roots h ∪ T) B ∧ LineBound (insert 0 (roots h ∪ T)) 3 := by
  have hg := LineBound.of_general (g.conic.mono ht)
  have hr := LineBound.of_general g.wheel.unit.general
  constructor
  · intro Y hy hc
    rcases patch ht hs hy hc with h|h|⟨x,hx,h⟩
    · exact (hg.weaken g.two) Y h hc
    · exact (hr.weaken g.two) Y h hc
    exact (g.rotate hx).cap Y h hc
  intro Y hy hc
  have hv : Y.erase 0 ⊆ roots h ∪ T := fun x hx =>
    (mem_insert.mp (hy (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
  have hu (X : Finset ℂ) (hh : Y.erase 0 ⊆ X) : Y ⊆ insert 0 X := by
    intro z hz
    by_cases hn : z = 0
    · exact mem_insert.mpr (Or.inl hn)
    exact mem_insert_of_mem (hh (mem_erase.mpr ⟨hn,hz⟩))
  rcases patch ht hs hv (hc.subset (coe_subset.mpr (erase_subset ..))) with h|h|⟨x,hx,h⟩
  · exact (hg.insert_point 0) Y (hu _ h) hc
  · exact (hr.insert_point 0) Y (hu _ h) hc
  exact (g.rotate hx).centered Y (hu _ h) hc

theorem maximal (g : Seed h p B d) (ht : T ⊆ layer h p)
    (hn : T.card+6 ≤ h) (hy : Y ⊆ insert 0 (roots h ∪ T)) (hl : h ≤ Y.card)
    (hq : OnConic Y) : Y = roots h := by
  have hs : Y \ roots h ⊆ insert 0 T := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    exact mem_insert.mpr ((mem_insert.mp (hy hx)).imp_right
      (fun h => (mem_union.mp h).resolve_left hx'))
  have hb := (card_le_card hs).trans (card_insert_le ..)
  have hc := card_sdiff_add_card_inter Y (roots h)
  have hr := circle_determines (by omega : 5 ≤ (Y ∩ roots h).card) g.wheel.unit hq
  apply eq_of_subset_of_card_le _ (by rwa [card_roots g.wheel.pos])
  intro x hx
  rcases mem_insert.mp (hy hx) with rfl|hv
  · exact (unit_ne (hr _ hx) rfl).elim
  exact (mem_union.mp hv).resolve_right
    (fun h => g.wheel.off ((g.norm (ht h)).symm.trans (hr _ hx)))

theorem pack (g : Seed h p B d) (hk : 30*k ≤ h) :
    ∃ P, Packed P h k B d := by
  obtain ⟨T,ht,hs,hc,hg,hm⟩ := g.select hk
  obtain ⟨hb,hb'⟩ := g.line_bounds ht hg
  have hu : SymmetricAtZero (roots h ∪ T) := by
    intro z hz
    exact mem_union.mpr ((mem_union.mp hz).imp
      (fun h => Moving.neg_root g.wheel.pos g.wheel.even h) (hs _))
  have hz : 0 ∉ roots h ∪ T := by
    intro h
    exact (mem_union.mp h).elim (fun h => unit_ne (g.wheel.unit _ h) rfl) (fun h => g.nz (ht h) rfl)
  have hn : 2*k+6 ≤ h := by have := g.wheel.big;omega
  refine ⟨_,hn,?_,hz,hb,hb',subset_union_left,circle g.wheel.unit,
    fun _ => g.maximal ht (by omega),center_codes hu hz,by rwa [card_lines]⟩
  rw [card_union_of_disjoint (g.disjoint.mono_left ht).symm,card_roots g.wheel.pos,hc]

end Seed
end Directions.BandGap.Lift.CapSharp
