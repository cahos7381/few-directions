/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.PaintTight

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

variable {A U : people x L → ℝ} {c : labels x L → ℝ} {H R : ℝ}

variable {δ ε : ℝ}

attribute [local irreducible] velocity
namespace Packet
variable {F : Packet D} {π : ProbabilityMeasure MacroPoint}

open Walking
variable {j k i t a₀ : ℤ} {y : Scene B} {ν : ProbabilityMeasure (Scene B)}

def sampleAt (F : Packet D) (n : ℕ) (t a : ℤ) :=
  (move B).root (decorate L x (F.paint n)) t a

structure Run (F : Packet D) (y : Scene B) where
  X : Start L x
  Y : TrueBase L y
  finite : FiniteRow y
  s : ℕ → ℕ
  t : ℕ → ℤ
  b : ℕ → ℤ
  grows : Tendsto s atTop atTop
  times : ∀ m, t m ∈ F.span (s m)
  places : ∀ m, b m ∈ F.span (s m)
  close : Tendsto (fun m => F.sampleAt (s m) (t m) (b m)) atTop (𝓝 y)

theorem Trial.run (h : F.Trial ν) (hx : Start L x) :
    ∀ᵐ y ∂(ν:Measure (Scene B)), Nonempty (Run F y) := by
  have hu : Trials x L F.N F.paint ν := h
  filter_upwards [h.truth hx,h.finite_row,Square.Limit.ae_realized hu] with y hy hf hh
  obtain ⟨s,t,b,hs,ht,hb,he⟩ := hh
  exact ⟨⟨hx,hy,hf,s,t,b,hs,ht,hb,he⟩⟩

namespace Run
variable (R : Run F y)

abbrev atSite (m : ℕ) := F.sampleAt (R.s m) (R.t m) (R.b m)
abbrev index (m : ℕ) (i : ℤ) := source x (R.t m) (R.b m+i)

theorem rank (j i : ℤ) :
    ∀ᶠ m in atTop, (system B).rank ((system B).root x (R.t m) (R.b m)) j i =
      (system B).rank (ground y) j i := by
  have hv (m : ℕ) : Paths.Valid (R.atSite m).1 := by
    unfold atSite sampleAt
    rw [Paths.root_eq]
    exact Paths.valid_translate R.X.valid _
  exact Paths.read_rank R.close R.Y.valid hv j i

theorem exchange (h : (system B).Swap (ground y) j i k) :
    ∀ᶠ m in atTop, (system B).Swap x (R.t m+j) (R.index m i) (R.index m k) := by
  filter_upwards [R.rank j i,R.rank j k,R.rank (j+1) i,R.rank (j+1) k]
    with m h₁ h₂ h₃ h₄
  apply (swap_source x (R.t m) (R.b m) j i k).mp
  simp only [Flow.Swap,Flip,h₁,h₂,h₃,h₄]
  exact h

theorem reading (j i : ℤ) (l : Fin 7) :
    Tendsto (fun m => (F.paint (R.s m) (R.t m+j,R.b m+i) l:ℝ)) atTop
      (𝓝 (hue y (j,i) l)) := by
  have ht := (hue_cont (B:=B) (j,i) l).continuousAt.tendsto.comp R.close
  exact ht.congr' (Eventually.of_forall fun _ => dec_hue ..)

theorem save (j i : ℤ) :
    Tendsto (fun m => notice L ((system B).root x (R.t m+j) (R.b m+i))) atTop
      (𝓝 (badge y (j,i))) := by
  have ht := (badge_cont (B:=B) (j,i)).continuousAt.tendsto.comp R.close
  exact ht.congr' (Eventually.of_forall fun _ => dec_badge ..)

end Run

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
