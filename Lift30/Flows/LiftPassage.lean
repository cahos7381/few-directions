/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftScope

/-!
# Every surviving four-tuple is counted in the finite dictionary
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Incidence

open MeasureTheory Topology Function Rank
open Directions.LatticeGap

variable {v u τ z c : ℤ → ℝ} {g : Tail.Grid ℤ} {δ : ℝ}
  {n m N B C H J : ℕ} {i j a b d e : ℤ} {Q F : ℤ → ℂ}


def package (Q : ℤ → ℂ) (w : Four) : Quad :=
  (Q w.1,Q w.2.1,Q w.2.2.1,Q w.2.2.2)

structure Passage (g : Tail.Grid ℤ) (v u τ z c : ℤ → ℝ) (δ : ℝ)
    (n N B C H J : ℕ) (Q F : ℤ → ℂ) : Prop where
  row : Row g v u τ z c
  positive : 0 < δ
  large : n ≤ N
  scope : Scope g v z c δ n N C
  plot : Realizes g J N Q F
  short : Short (dictionary τ c B C N) H

namespace Passage

variable (h : Passage g v u τ z c δ n N B C H J Q F)
include h

theorem edge (hi : i ∈ Tail.axis n) (hj : j ∈ Tail.axis n)
    (hgap : gap δ (marks v z i) (marks v z j))
    (hok : j ∉ ban g n (unusual τ c 0 B N) i) :
    g.hit i j ∈ legal τ c B C N ∧
    Edge (coords v u z N Q) (dictionary τ c B C N) (menu τ c B C N F)
      (Q i) (Q j) (tag τ c (g.hit i j)) := by
  obtain ⟨ht,hc⟩ := h.scope hi hj hgap
  have he := apart h.positive hgap
  have hl := legal_of_good hj he ht hc hok
  have hi' := axis_sub h.large hi
  have hj' := axis_sub h.large hj
  refine ⟨hl,h.row.chord h.plot hi' hj' he,mem_image_of_mem _ hl,?_⟩
  rw [h.plot.reads hi' hj' he ht]
  exact menu_mem hl

theorem different (hi : i ∈ Tail.axis n) (hj : j ∈ Tail.axis n)
    (hgap : gap δ (marks v z i) (marks v z j)) : Q i ≠ Q j :=
  fun hh => apart h.positive hgap (h.plot.injective (axis_sub h.large hi) (axis_sub h.large hj) hh)

theorem clean (hi : g.hit a i ∈ legal τ c B C N) (hj : j ∈ Tail.axis n)
    (h₁ : gap δ (marks v z a) (marks v z i)) (h₂ : gap δ (marks v z a) (marks v z j))
    (he : ray (marks v z a) (marks v z i) ≠ ray (marks v z a) (marks v z j))
    (hb : j ∉ ban g n (band B (g.hit a i)) a) :
    Clean (dictionary τ c B C N) H (tag τ c (g.hit a i)) (tag τ c (g.hit a j)) := by
  have hx := apart h.positive h₁
  have hy := apart h.positive h₂
  rw [h.row.ray_eq hx,h.row.ray_eq hy] at he
  exact h.short.clean (separate_times hi hj hy hb) he

theorem count (ha : a ∈ Tail.axis n) (hb : b ∈ Tail.axis n) (hd : d ∈ Tail.axis n)
    (he : e ∈ Tail.axis n)
    (hf : Fan δ (marks v z a) (marks v z b) (marks v z d) (marks v z e))
    (hu : Good g n B (unusual τ c 0 B N) a b d e) :
    Configuration (coords v u z N Q) ((Tail.axis n).image Q)
      (dictionary τ c B C N) (menu τ c B C N F) H (package Q (a,b,d,e)) := by
  obtain ⟨h₁,h₁'⟩ := h.edge ha hb hf.ab hu.xu
  obtain ⟨h₂,h₂'⟩ := h.edge ha hd hf.ac hu.xy
  obtain ⟨_,h₃'⟩ := h.edge ha he hf.ad hu.xz
  have h₄ := (h.edge hb hd hf.bc hu.uy).2
  have h₅ := (h.edge hb he hf.bd hu.uz).2
  have h₆ := (h.edge hd he hf.cd hu.yz).2
  refine ⟨⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb,mem_image_of_mem _ hd,mem_image_of_mem _ he,
    h.different ha hb hf.ab,h.different ha hd hf.ac,h.different ha he hf.ad,
    h.different hb hd hf.bc,h.different hb he hf.bd,h.different hd he hf.cd⟩,
    _,_,_,_,_,_,h₁',h₃',h₂',h₅,h₆,h₄,h.clean h₁ he hf.ab hf.ad hf.right hu.uz',?_,
    h.clean h₁ hd hf.ab hf.ac hf.left hu.uy'⟩
  have hne := apart h.positive hf.ad
  have hm := hf.ends
  rw [h.row.ray_eq (apart h.positive hf.ac),h.row.ray_eq hne] at hm
  exact h.short.clean (separate_times h₂ he hne hu.yz').symm hm.symm

end Passage

end Directions.BandGap.Lift.Incidence
