/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildPattern
public import Lift30.Ranks.RankSiteLaw

/-!
# A record for which only unequal speeds must cross
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
structure Matrix where
  rank : ℤ → ℤ → ℤ
  hit : ℤ → ℤ → ℤ

def Matrix.Drifts (d : Matrix) (v : ℤ → ℝ) :=
  ∀ i, Drift (fun j => d.rank j i) (v i)

structure AccurateHits (d : Matrix) (v : ℤ → ℝ) : Prop where
  distinct : ∀ j, Injective (d.rank j)
  drifts : d.Drifts v
  order : ∀ {l r i k}, l ≤ r → v i ≠ v k →
    (Flip (d.rank l) (d.rank r) i k ↔ l ≤ d.hit i k ∧ d.hit i k < r)

def TransitiveHits (d : Matrix) (v : ℤ → ℝ) (s : Scale) : Prop :=
  ∀ {i k l}, v i ≠ v k → v k ≠ v l → v i ≠ v l → ∀ h,
    s.Linked h (d.hit i k) (d.hit k l) → s.Linked h (d.hit i k) (d.hit i l)

namespace Flow
variable {Ω : Type*} (P : Flow Ω) (ω : Ω)

def contact (i k : ℤ) : ℤ :=
  if h : ∃ j, P.Swap ω j i k then h.choose else 0

def grid : Matrix where
  rank := P.rank ω
  hit := P.contact ω

variable {P ω}

theorem Travelling.contacts (h : P.Travelling ω) {i k : ℤ} (hi : P.speed ω i ≠ P.speed ω k) :
    P.Swap ω (P.contact ω i k) i k := by
  have he := exists_swap (F := P) (ω := ω) h _ _ hi
  rw [contact,dite_eq_left he]
  exact he.choose_spec

theorem Travelling.grid (h : P.Travelling ω) (hs : P.Single ω) :
    AccurateHits (P.grid ω) (P.speed ω) :=
  ⟨fun j => (P.bij ω j).1,h,fun hlr hi => hs.flip_iff hlr (h.contacts hi)⟩
end Flow

end Directions.BandGap.Lift.Rank.Wild
