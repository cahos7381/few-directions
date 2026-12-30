/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.FlowPlot
public import Mathlib.Tactic.Choose

/-!
# Subquadratic frequency of the five-crossing witness
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average
variable {Ω : Type*}

namespace Flow

variable (P : Flow Ω)

open Escape28.Clock

variable {P} {ω : Ω} {B L T q : ℕ}

theorem FinitePlots.sparse (h : P.FinitePlots ω B) (hs : P.Single ω)
    (hL : L ≤ T) (hq : 0 < q) (ht : LineBound.horizon B q (2*L+1) 17 ≤ T)
    {A : Finset (ℕ × ℕ)} (ha : ∀ w ∈ A, w.1 < T ∧ w.2 < T)
    (hc : ∀ w ∈ A, P.Cell ω B L w.1 w.2) : q * A.card < T^2 := by
  obtain ⟨Q,D,hp⟩ := h (8*T)
  have hT : 0 < T := by unfold LineBound.horizon at ht; omega
  have hn : ((Tail.axis (8*T)).image Q).card ≤ 17*T := by
    refine card_image_le.trans ?_
    rw [Tail.size_axis]
    omega
  have hg (t : ℕ) (_ : t < T) : (labels L D t).card ≤ 2*L+1 :=
    card_image_le.trans (Tail.size_axis _).le
  unfold Cell at hc
  choose! x u y hr hw using hc
  choose! z hz using fun w h => (hw w h).one
  let p (w : ℕ × ℕ) := (Q (x w), Q (y w))
  have he (w) (h : w ∈ A) := (hz w h).inside (hr w h) (ha w h).1 (ha w h).2 hL
  have hi : Set.InjOn p ↑A := by
    intro a ha' b hb' heq
    have h₁ : x a = x b :=
      hp.injective (he _ ha').1 (he _ hb').1 (congrArg Prod.fst heq)
    have h₂ : y a = y b :=
      hp.injective (he _ ha').2.2.1 (he _ hb').2.2.1 (congrArg Prod.snd heq)
    have hh := (hz a ha').2.1
    rw [h₁,h₂] at hh
    have h₃ := hs hh (hz b hb').2.1
    have hh' := hr a ha'
    rw [h₁,h₃,hr b hb'] at hh'
    exact Prod.ext (Int.ofNat_injective h₃) (Int.ofNat_injective hh'.symm)
  apply LineBound.grid_sparse hq ht hp.general hn hg (P.partner ω (8*T) Q)
    (fun a h => (ha a h).1) hi
  exact fun w h => hp.in_column (hw w h) (hr w h) (ha w h).1 (ha w h).2 hL

theorem Separated.sparse (h : P.Separated ω) (hp : P.FinitePlots ω B) (hs : P.Single ω)
    (hL : L ≤ T) (hq : 0 < q) (ht : LineBound.horizon B q (2*L+1) 17 ≤ T) :
    q * #{w ∈ (range T ×ˢ range T) | P.Witness (P.root ω w.1 w.2) B L} < T^2 := by
  apply hp.sparse hs hL hq ht
  · intro w hw
    simpa only [mem_product, mem_range] using (mem_filter.mp hw).1
  · intro w hw
    exact (h.witness B L w.1 w.2).mp (mem_filter.mp hw).2

end Flow

end Directions.BandGap.Lift.Rank
