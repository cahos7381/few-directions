/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.BandSupply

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

def region (g : ℝ) := 40*(windowScale g)^2

structure Kit (x : State B) (L : ℝ) extends BoxPack x L where
  drawn : Drawn x
  large : Adequate x L
  A : ℕ
  N : ℕ
  d : ℕ
  K : ℕ
  axis : 0 < A
  steps : 0 < N
  margin : 100 < ρ*N
  local_supply : ∀ᶠ n : ℕ in atTop, Local x L (region g) A N d K n
  diffuse : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ((close (short x L) (A*n) δ).card:ℝ) ≤ ε*(n:ℝ)^2

theorem make_kit {ξ : ProbabilityMeasure Row.Speed} (hx : Drawn x)
    (ha : Adequate x L) (h : BandLaw x L ξ) (hs : Column.Steady L x) :
    Nonempty (Kit x L) := by
  obtain ⟨H⟩ := h.boxes ha
  obtain ⟨N,hn⟩ := exists_nat_gt (100/H.ρ)
  have hp := H.density
  have hn' : 0 < (N:ℝ) := lt_trans (by positivity) hn
  have hN : 0 < N := by exact_mod_cast hn'
  obtain ⟨A,d,K,hA,ht⟩ := supply hx ha hs (region H.g) N hN
  refine ⟨⟨H,hx,ha,A,N,d,K,hA,hN,?_,ht,fun _ => h.few_close A⟩⟩
  rwa [mul_comm,←div_lt_iff₀ hp]

namespace Kit

variable (D : Kit x L)

abbrev W := stock x L D.d D.K
abbrev radius := region D.g
abbrev width (n : ℕ) := count D.N n
abbrev points (n : ℕ) := core x L D.radius D.A n
abbrev lights (n : ℕ) := tags x L D.radius D.A n D.d D.K
abbrev discards (n : ℕ) := bad (D.points n) (D.lights n) (D.width n)
def Good (n : ℕ) (p : people x L) := p ∈ D.points n ∧ p ∉ D.discards n
def FrameTime (n : ℕ) (Z S : ℝ) : Prop :=
  n ≤ |S| ∧ |S| ≤ 2*(windowScale D.g)^2*n ∧ |Z| ≤ 8*|S|

structure Stage (n : ℕ) : Prop extends Local x L D.radius D.A D.N D.d D.K n where
  scale : D.M < n

theorem stages : ∀ᶠ n : ℕ in atTop, D.Stage n := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [D.local_supply,ht.eventually (eventually_gt_atTop D.M)] with n hn ht'
  exact ⟨hn,ht'⟩

theorem min_window : 1 ≤ windowScale D.g := D.centers.scale.windowScale_bounds.1

theorem min_square : 1 ≤ windowScale D.g ^ 2 := one_le_pow₀ D.min_window

theorem radius_lb : 40 ≤ D.radius := by
  unfold radius region
  linarith only [D.min_square]

variable {D : Kit x L}

theorem Stage.pos (h : D.Stage n) : 0 < (n:ℝ) := lt_of_le_of_lt D.threshold h.scale

theorem Stage.wide (h : D.Stage n) : 0 < D.width n := count_pos D.steps h.enough

theorem Stage.low (h : D.Stage n) : n ≤ 2*D.N*D.width n := count_low D.steps h.enough

theorem Stage.few_bad (h : D.Stage n) : (D.discards n).card < D.width n :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) h.toLocal.few

theorem Stage.small (h : D.Stage n) : 8*(D.d+1)*(D.discards n).card < n :=
  lt_of_lt_of_le h.toLocal.few (Nat.div_le_self _ _)

theorem Stage.large (h : D.Stage n) (ht : D.FrameTime n Z S) :
    100*(D.width n:ℝ) < D.ρ * |S| := by
  have hm : 0 < (D.width n:ℝ) := by exact_mod_cast h.wide
  have hn : (D.N:ℝ)*D.width n ≤ n := by
    exact_mod_cast Nat.mul_div_le n D.N
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right D.margin hm)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hn.trans ht.1) D.density.le

theorem Good.sparse (hp : D.Good n p) :
    (neighbors (D.points n) (D.lights n) p).card < 2*D.width n :=
  lt_of_not_ge (fun hh => hp.2 (mem_filter.mpr ⟨hp.1,hh⟩))

theorem Stage.high_mem (h : D.Stage n) (hp : |high x L p| ≤ D.radius*n) :
    p ∈ D.points n := (core_iff h.ranges).mpr hp

theorem Stage.inner (h : D.Stage n) (hp : |high x L p| ≤ 13*n) : p ∈ D.points n :=
  h.high_mem (hp.trans (mul_le_mul_of_nonneg_right (by linarith only [D.radius_lb]) h.pos.le))

theorem FrameTime.bound (ht : D.FrameTime n Z S) : |S| ≤ D.radius*n :=
  ht.2.1.trans (mul_le_mul_of_nonneg_right
    (by unfold radius region; linarith only [sq_nonneg (windowScale D.g)]) (Nat.cast_nonneg _))

theorem FrameTime.nonzero (ht : D.FrameTime n Z S) (h : D.Stage n) : S ≠ 0 :=
  abs_pos.mp (h.pos.trans_le ht.1)

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
