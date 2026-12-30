/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildLocation

/-!
# A stationary physical readback for slowly growing line bounds
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

variable {P : ℕ → Finset ℂ} {D : ℕ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}

structure PhysicalSample (x : State B) (S : ℕ → Sheet B) (w : ℕ → Tail.Window)
    (z u : ℤ → ℝ) (g : ℕ → ℝ) : Prop extends RealRead x S w z u g where
  grows : Tendsto (fun n => (S n).points.card) atTop atTop
  located : ∀ i k, i ≠ k → (system B).speed x i = (system B).speed x k → Located S w i k

theorem Weak.readback (e : Weak h φ ν) (hl : SlowLines P D) {G : Keep} (hG : Large P G) :
    ∀ᵐ x ∂(ν : Measure (State B)), (system B).Three x →
      ∃ (p : ℕ → ℕ) (w : ℕ → Tail.Window) (z u : ℤ → ℝ) (g : ℕ → ℝ),
        Tendsto p atTop atTop ∧ (∀ n, w n ∈ box (P (p n)) ∧ G n (p n) (w n)) ∧
        PhysicalSample x (sheet h ∘ p) w z u g := by
  let H := skipPairs P (fun L n => alarms (P n) L)
  have hH : Large P H := (hl.rare h).large h
  have hC : Large P (fun L n w => G L n w ∧ H L n w) := by
    intro L q
    filter_upwards [hG L (2*q),hH L (2*q)] with n hg hh
    have hs : {w ∈ box (P n) | ¬(G L n w ∧ H L n w)} ⊆
        {w ∈ box (P n) | ¬ G L n w} ∪ {w ∈ box (P n) | ¬ H L n w} := by
      intro i hi
      simp only [mem_filter,mem_union] at *
      tauto
    have he := Nat.mul_le_mul_left q ((card_le_card hs).trans (card_union_le ..))
    rw [Nat.mul_add] at he
    rw [mul_assoc] at hg hh
    have ha := he.trans (show _ ≤ (box (P n)).card by omega)
    convert ha using 3
    ext v
    simp only [mem_filter]
  filter_upwards [e.regular,e.select hC] with x hr hs h₃
  obtain ⟨p,w,hd,hp,hw⟩ := hs
  obtain ⟨a,b,_,hab,_⟩ := h₃.sorted
  obtain ⟨u,hu,hg,he⟩ := hd.recover hr h₃ hab
  have hm : RealRead x (sheet h ∘ p) w _ u _ := ⟨hd,hu,hg,he⟩
  have ha : Harmless (sheet h ∘ p) w := fun n => (hw n).2.2
  refine ⟨p,w,_,u,_,hp,fun n => ⟨(hw n).1,(hw n).2.1⟩,hm,h.size.comp hp,?_⟩
  exact fun i k hi he => hm.location ha (h.size.comp hp) he hi

end Drawing

end Directions.BandGap.Lift.Rank.Wild
