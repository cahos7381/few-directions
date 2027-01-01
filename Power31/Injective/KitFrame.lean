/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.KitChoose

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30
open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {Z S : ℝ}

namespace Kit
variable {D : Kit x L} {n : ℕ}

variable {W : Set (labels x L)} {Y : Set (people x L)} {C : Fin 6 → Finset (people x L)}
  {i₀ i₁ i₂ : Fin 6} {f : Fin 6 → people x L}

abbrev frame (x : State B) (L : ℝ) :=
  MarkedFrame (along x L) (high x L) (whenAt x L) (joins x L)

abbrev repaired (D : Kit x L) :=
  Exact.Repaired (along x L) (high x L) (whenAt x L) (joins x L) D.W

theorem Rack.apart (h : D.Rack W Z S Y f) (i j : Fin 6) (hij : i ≠ j) : f i ≠ f j := by
  obtain ⟨_,_,he,_⟩ := h.pairs i j hij
  exact edge_ne he

theorem Rack.general (h : D.Rack W Z S Y f) (i j k : Fin 6)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    secTime (along x L) (high x L) (f i) (f j) ≠ secTime (along x L) (high x L) (f i) (f k) := by
  intro he
  have hm := D.centers.triple_gap hij hik hjk (bounded _) (bounded _) (bounded _)
    (h.box i) (h.box j) (h.box k)
  change D.g/128 < |secTime (along x L) (display (high x L) Z S) (f i) (f j)-
    secTime (along x L) (display (high x L) Z S) (f i) (f k)| at hm
  rw [display_sec,display_sec,he,sub_self,abs_zero] at hm
  linarith only [hm,D.centers.scale.pos]

theorem Rack.marked (h : D.Rack W Z S Y f) {W' : Set (labels x L)}
    {Y' : Set (people x L)} (hy : Y' ⊆ Y)
    (hw : ∀ a ∈ W, |whenAt x L a| < |S| → a ∈ W') :
    frame x L W' Y' := by
  have small {p q} (hl : D.Locked W S p q) :
      ∃ a ∈ W', joins x L p q a ∧ secTime (along x L) (high x L) p q = whenAt x L a := by
    obtain ⟨a,ha,he,hb⟩ := hl
    have hs := hb.trans_lt (mul_lt_of_lt_one_left (abs_pos.mpr h.nonzero)
      (shrink_lt D.centers.scale.pos))
    exact ⟨a,hw a ha hs,he,D.drawn.sec he⟩
  refine ⟨Set.range f,⟨_,Set.mem_range_self 0,_,Set.mem_range_self 1,h.apart 0 1 (by decide)⟩,
    ?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
    obtain ⟨a,ha,he,_⟩ := small (h.pairs i j (fun e => hij (congrArg f e)))
    exact ⟨a,ha,he⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ hij hik hjk
    exact h.general i j k (fun e => hij (congrArg f e)) (fun e => hik (congrArg f e))
      (fun e => hjk (congrArg f e))
  intro p hp
  obtain ⟨i,j,k,hij,hik,hjk,ht⟩ := h.sees p (hy hp)
  obtain ⟨a,ha,ea,sa⟩ := small (ht i (.inl rfl)).2
  obtain ⟨b,hb,eb,sb⟩ := small (ht j (.inr (.inl rfl))).2
  obtain ⟨c,hc,ec,sc⟩ := small (ht k (.inr (.inr rfl))).2
  by_cases he : whenAt x L a = whenAt x L b
  · refine ⟨f i,Set.mem_range_self _,f k,Set.mem_range_self _,a,ha,c,hc,ea,ec,?_⟩
    intro he'
    have hv := D.drawn.along_injective L
    exact h.general i j k hij hik hjk
      ((secTime_concurrent hv (h.apart i j hij) (sa.trans (he.trans sb.symm))).trans
       (secTime_concurrent hv (h.apart i k hik) (sa.trans (he'.trans sc.symm))).symm)
  exact ⟨f i,Set.mem_range_self _,f j,Set.mem_range_self _,a,ha,b,hb,ea,eb,he⟩

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
