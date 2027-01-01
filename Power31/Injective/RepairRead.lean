/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.AlgebraicRead
public import Power31.Injective.RepairRatio

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average Wiring

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {S : ℕ → Sheet B} {w : ℕ → Tail.Window} {g : ℕ → ℝ} {z u : ℤ → ℝ}
  {R : Set ℤ} {i k l t : ℤ}

def bandLabels (x : State B) (R : Set ℤ) : Set ℤ :=
  {t | ∃ i j : R, (system B).Swap x t i j}

def bandTime (x : State B) (R : Set ℤ) : bandLabels x R → ℝ :=
  fun t => watch x t

def bandEdge (x : State B) (R : Set ℤ) (i j : R) (t : bandLabels x R) :=
  (system B).Swap x t i j

def bandMark (v : ℤ → ℝ) (R : Set ℤ) : R → ℝ := fun i => v i

/-- The repaired frame condition and the infinitesimal rigidity conclusion
are needed on a single band at a time. -/
def Controlled (x : State B) (z u : ℤ → ℝ) (R : Set ℤ) : Prop :=
  (∃ W M, Exact.Repair (bandMark z R) (bandMark u R) (bandTime x R) (bandEdge x R) W M) ∧
    Lift30.ClockRigidity (bandMark z R) (bandTime x R) (bandEdge x R)

/-- Values of exact columns in the sample's clock frame. -/
def frameT (x : State B) (S : ℕ → Sheet B) (w : ℕ → Tail.Window) (j : ℤ) :=
  lag (Slope S w) (hand x) 0 j

def frameV (x : State B) (S : ℕ → Sheet B) (w : ℕ → Tail.Window)
    (z : ℤ → ℝ) (g : ℕ → ℝ) (i : ℤ) (n : ℕ) :=
  z 0 + (Xcoord S w n i - Xcoord S w n 0) * edge (Slope S w) n (hand x) / g n

def frameU (S : ℕ → Sheet B) (w : ℕ → Tail.Window)
    (u : ℤ → ℝ) (g : ℕ → ℝ) (i : ℤ) (n : ℕ) :=
  u 0 + levelDiff S w 0 i 0 n / g n

theorem RealRead.frame_horiz (h : RealRead x S w z u g) (i : ℤ) :
    Tendsto (frameV x S w z g i) atTop (𝓝 (z i)) := by
  have hh := (tendsto_const_nhds (x:=z 0)).add
    ((h.projects (hand x) i 0).sub (h.projects (hand x+1) i 0))
  have he : z 0 + ((u i - watch x (hand x)*z i - (u 0 - watch x (hand x)*z 0)) -
      (u i - watch x (hand x+1)*z i - (u 0 - watch x (hand x+1)*z 0))) = z i := by
    linear_combination (z i-z 0)*h.model.unit
  rw [he] at hh
  apply hh.congr'
  filter_upwards with n
  simp only [frameV,levelDiff,level,edge,Slope,Xcoord,div_eq_mul_inv]
  ring

theorem RealRead.frame_vert (h : RealRead x S w z u g) (i : ℤ) :
    Tendsto (frameU S w u g i) atTop (𝓝 (u i)) := by
  have hh := (tendsto_const_nhds (x:=u 0)).add (h.projects 0 i 0)
  rw [h.model.zero,zero_mul,zero_mul,sub_zero,sub_zero,add_sub_cancel] at hh
  exact hh

theorem RealRead.frame_time (h : RealRead x S w z u g) (j : ℤ) :
    Tendsto (frameT x S w j) atTop (𝓝 (watch x j)) :=
  (h.data.model h.model.regular h.model.many).1.limit j

theorem RealRead.frame_swap (h : RealRead x S w z u g)
    (hs : (system B).Swap x t i k) :
    ∀ᶠ n in atTop, frameU S w u g i n - frameU S w u g k n =
      frameT x S w t n * (frameV x S w z g i n - frameV x S w z g k n) := by
  filter_upwards [h.data.swap hs,h.data.observes.pos (hand x)] with n hn hp
  have he := (S n).meet_at (w n) hn
  have hne := hp.ne'
  simp only [frameT,lag,frameV,frameU,add_sub_add_left_eq_sub,levelDiff,level,Xcoord,Slope]
  change _ = (_ / edge (Slope S w) n (hand x)) * _
  rw [←sub_div,←sub_div,←sub_mul,←mul_div_assoc,
    div_mul_eq_mul_div,←mul_assoc,mul_div_cancel_right₀ _ (show edge (Slope S w) n (hand x) ≠ 0 from hne)]
  congr 1
  linear_combination he

theorem RealRead.draw (h : RealRead x S w z u g)
    (hi : Injective ((system B).speed x)) (R : Set ℤ) :
    Exact.Drawing atTop (bandMark z R) (bandMark u R) (bandTime x R) (bandEdge x R)
      (fun i => frameV x S w z g i) (fun i => frameU S w u g i)
      (fun j => frameT x S w j) := by
  refine ⟨fun i k he => Subtype.ext (hi ((h.model.equal i k).mpr he)),?_,
    fun i => h.frame_horiz i,fun i => h.frame_vert i,fun j => h.frame_time j,
    fun _ _ _ hs => h.frame_swap hs⟩
  intro i k t hs
  have hn := hi.ne ((system B).swap_ne (show (system B).Swap x t i k from hs))
  have he := h.model.meets hn
  have ht : ((system B).grid x).hit i k = t :=
    h.data.single (h.model.regular.typical.moves.contacts hn) hs
  rw [ht,mul_comm] at he
  exact he

end Drawing
end Directions.BandGap.Lift.Rank.Wild
