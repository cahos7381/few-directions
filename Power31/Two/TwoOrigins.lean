/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoPool

/-!
# Extracting physical observations from mixed origins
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

open Wiring
open Projection (spot)


open Shelves
variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}
  {D L k C j : ℕ}

variable {W : ℕ → Finset Tail.Window} {z : ℤ}

theorem Pool.subseq (hw : Pool S z W) {ψ : ℕ → ℕ} (hh : Tendsto ψ atTop atTop) :
    Pool (S ∘ ψ) z (W ∘ ψ) := by
  constructor
  intro p w hp hm
  exact hw.select _ w (hh.comp hp) hm

theorem Pool.uniform {A : ℕ → Sheet B → Tail.Window → Prop} (hw : Pool S z W)
    (ha : ∀ {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window} {f : ℕ → ℕ}, Core z x →
      Reads x S w → Table S w → Tendsto f atTop atTop → ∀ᶠ n in atTop, A (f n) (S n) (w n)) :
    ∃ L, ∀ᶠ n in atTop, ∀ w ∈ W n, A L (S n) w := by
  by_contra! hno
  have h (i : ℕ) : ∃ n, i ≤ n ∧ ∃ w ∈ W n, ¬A i (S n) w := frequently_atTop.mp (hno i) i
  choose p hp w hm he using h
  obtain ⟨g,x,hg,hx,hr,ht⟩ := hw.select p w (tendsto_atTop_mono hp tendsto_id) hm
  obtain ⟨n,hn⟩ := (ha hx hr ht hg).exists
  exact he (g n) hn

theorem Pool.eventually {A : Sheet B → Tail.Window → Prop} (hw : Pool S z W)
    (ha : ∀ {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}, Core z x →
      Reads x S w → Table S w → ∀ᶠ n in atTop, A (S n) (w n)) :
    ∀ᶠ n in atTop, ∀ w ∈ W n, A (S n) w :=
  (hw.uniform (A:=fun _ => A) (fun h₁ h₂ h₃ _ => ha h₁ h₂ h₃)).choose_spec

def markEdge (s : Sheet B) (z : ℤ) (w : Tail.Window) := (s.pointAt w 0,s.pointAt w z)

def crossings (s : Sheet B) (z : ℤ) (W : Finset Tail.Window) := W.image (markEdge s z)

theorem Pool.crossings (hw : Pool S z W) :
    ∀ᶠ n in atTop, Drawing.crossings (S n) z (W n) ⊆ (S n).points.offDiag ∧
      (Drawing.crossings (S n) z (W n)).card = (W n).card := by
  let A := fun (s : Sheet B) (w : Tail.Window) =>
    markEdge s z w ∈ s.points.offDiag ∧ center s.points (markEdge s z w,(0,0)) = w
  have h : ∀ᶠ n in atTop, ∀ w ∈ W n, A (S n) w := by
    apply hw.eventually
    intro x S w hx hr _
    have hs := hx.starts.2
    filter_upwards [hr.mem 0,hr.mem z,hr.ne ((system B).swap_ne hs),hr.center_of hs]
      with n hu hv hn hc
    exact ⟨mem_offDiag.mpr ⟨hu,hv,hn⟩,hc⟩
  filter_upwards [h] with n hn
  constructor
  · intro p hp
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
    exact (hn w hw).1
  apply card_image_of_injOn
  intro u hu v hv he
  exact (hn u hu).2.symm.trans ((congrArg (fun e => center (S n).points (e,(0,0))) he).trans
    (hn v hv).2)

theorem Weak.observations (e : Weak h φ ν) (hl : SlowLines P D)
    (hp : ∃ᵐ x ∂(ν : Measure (State B)), ¬(system B).Three x ∧ ¬OneSpeed x) :
    ∃ (z : ℤ) (W : ℕ → Finset Tail.Window) (q : ℕ), Pool (sheet h ∘ φ) z W ∧
      ∀ᶠ n in atTop, crossings (sheet h (φ n)) z (W n) ⊆ (P (φ n)).offDiag ∧
        (P (φ n)).card^2 ≤ q*(crossings (sheet h (φ n)) z (W n)).card := by
  obtain ⟨z,W,q,hw,hd⟩ := e.pool hl hp
  refine ⟨z,W,q,hw,?_⟩
  filter_upwards [hw.crossings,hd] with n hn hd
  exact ⟨hn.1,hd.trans_eq (congrArg (q*·) hn.2.symm)⟩

end Drawing

end Directions.BandGap.Lift.Rank.Wild
