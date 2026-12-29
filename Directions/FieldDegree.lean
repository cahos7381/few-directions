module

public import Directions.Staircase.StaircaseGraph
public import Directions.Staircase.JamisonEscapeWindow

/-!
# The field-degree staircase in convex and general position

The graph formula uses a fixed real budget ratio. In general position
the upper endpoint is that of the public classification in this library.
-/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace Directions.Arithmetic.Stair.Graph

variable {α y : ℝ}

/-- No convexity assumption within the classification interval. -/
theorem general (ha : 1<α) (hb : α < 69880/45961) :
    MapClusterPt y atTop (scaledDegree α) ↔ y ∈ heights α :=
  formula (lawField ha.le hb) ha (by linarith)

/-- Only finite slopes must be in the field in one real affine frame. -/
theorem general_frame (ha : 1<α) (hb : α < 69880/45961) :
    MapClusterPt y atTop (scaled (sequence FrameCount α)) ↔ y ∈ heights α :=
  formula (lawFrame ha.le hb) ha (by linarith)

end Directions.Arithmetic.Stair.Graph

namespace Directions.FieldDegree

open Arithmetic Arithmetic.Stair Literal

/-- The number field may vary. In both models count distinct slopes of
unordered pairs in the Cartesian plane, including a possible vertical.
With convexity required, every point is an extreme point of the hull. -/
def Feasible (convex : Bool) (n M d : ℕ) : Prop :=
  ∃ (K : IntermediateField ℚ ℝ) (_ : FiniteDimensional ℚ K),
    Module.finrank ℚ K = d ∧ ∃ P : Finset ℂ,
      P.card = n ∧ NoThreeCollinear P ∧
      (∀ z ∈ P, z.re ∈ K ∧ z.im ∈ K) ∧
      (convex = true → ∀ z ∈ P, z ∈ (convexHull ℝ (P : Set ℂ)).extremePoints ℝ) ∧
      (slopes P).card ≤ M

/-- The minimum is used only on the eventual nonempty range of feasible budgets. -/
def cost (convex : Bool) (n M : ℕ) : ℕ := sInf {d | Feasible convex n M d}

def normalized (convex : Bool) (α : ℝ) (n : ℕ) : ℝ :=
  Real.log (Real.log n) * cost convex n ⌊α * n⌋₊ / n

def LimitOf (f : ℕ → ℝ) (y : ℝ) : Prop :=
  ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (f ∘ u) atTop (𝓝 y)

variable {n M d : ℕ} {α y : ℝ}

theorem feasible_convex :
    Feasible true n M d ↔ HasBudget ConvexCount n M d := by
  constructor
  · rintro ⟨K, hK, hd, P, hc, hg, hp, hv, hm⟩
    rw [card_slopes] at hm
    exact ⟨K, hK, hd, _, hm, P, hc, no_three_iff.mp hg, hp, hv rfl, rfl⟩
  rintro ⟨K, hK, hd, m, hm, P, hc, hg, hp, hv, rfl⟩
  exact ⟨K, hK, hd, P, hc, no_three_iff.mpr hg, hp, fun _ => hv, by rwa [card_slopes]⟩

theorem feasible_general :
    Feasible false n M d ↔ HasBudget FieldCount n M d := by
  constructor
  · rintro ⟨K, hK, hd, P, hc, hg, hp, _, hm⟩
    exact ⟨K, hK, hd, _, hm, P, hc, hg, hp, rfl⟩
  rintro ⟨K, hK, hd, m, hm, P, hc, hg, hp, rfl⟩
  exact ⟨K, hK, hd, P, hc, hg, hp, fun h => by contradiction, hm⟩

theorem normalized_convex (a : ℝ) :
    normalized true a = scaled (sequence ConvexCount a) := by
  funext i
  simp only [normalized, cost, feasible_convex]
  rfl

theorem normalized_general (a : ℝ) :
    normalized false a = scaledDegree a := by
  funext i
  simp only [normalized, cost, feasible_general]
  rfl

theorem subsequence (f : ℕ → ℝ) : LimitOf f y ↔ MapClusterPt y atTop f := by
  constructor
  · rintro ⟨u, hu, ht⟩
    exact MapClusterPt.of_comp hu.tendsto_atTop ht.mapClusterPt
  exact MapClusterPt.tendsto_subseq

/-- A literal floor/ceiling formula including both endpoints at a jump. -/
def Interval (a : ℝ) : Set ℝ :=
  let A := Real.exp (-Real.eulerMascheroniConstant) / 2
  let r := 1 / (2-a)
  Set.Icc (A / (⌊r⌋₊ : ℝ)) (A / ((⌈r⌉₊ : ℝ) - 1))

theorem interval_eq (ha : 1 < α) (hb : α < 2) : Interval α = Graph.heights α := by
  have h := (Graph.index_pos (Graph.pos_gt ha hb)).2
  rw [Graph.heights, Graph.level_formula, Graph.level_formula,
    Nat.cast_sub (by omega : 1 ≤ ⌈Graph.position α⌉₊), Nat.cast_one]
  rfl

/-- The complete graph for points in convex position. -/
theorem staircase (ha : 1 < α) (hb : α < 2) :
    LimitOf (normalized true α) y ↔ y ∈ Interval α := by
  rw [normalized_convex, subsequence, interval_eq ha hb]
  exact Graph.convex ha hb

/-- Includes the first jump and an open interval to its right. -/
theorem unrestricted (ha : 1 < α) (hb : α < 69880/45961) :
    LimitOf (normalized false α) y ↔ y ∈ Interval α := by
  rw [normalized_general, subsequence, interval_eq ha (by linarith)]
  exact Graph.general ha hb

/-- A minimizing order, attained over a field of precisely half its totient. -/
theorem finite_minimum (hn : 60000000000000 ≤ n) (hM : n ≤ M) (hm : M + 7 ≤ 2*n) :
    ∃ h : ℕ, (∃ j : ℕ, 0 < j ∧ n ≤ j*h ∧ (2*j-1)*h ≤ M) ∧
      (∀ t : ℕ, (∃ j : ℕ, 0 < j ∧ n ≤ j*t ∧ (2*j-1)*t ≤ M) → h.totient ≤ t.totient) ∧
      2 * cost true n M = h.totient ∧ Feasible true n M (cost true n M) := by
  obtain ⟨h, hw, hmin, he, _, hc, _⟩ := jamison_staircase_minimum hn hM hm
  have ho : cost true n M = h.totient/2 := by
    simp only [cost, feasible_convex]
    exact hc.csInf_eq
  rw [ho]
  exact ⟨h, hw, hmin, he, feasible_convex.mpr hc.1⟩

end Directions.FieldDegree
