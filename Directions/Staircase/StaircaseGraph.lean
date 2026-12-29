module

public import Directions.Staircase.JamisonStaircase

/-!
# One formula for the whole staircase

The existing Law.step and Law.cluster carry the geometric and arithmetic work.
This file combines them, then derives inverse and translation laws.
The domain is strictly 1 < α < 2. No uniformity in moving budgets is assumed.
-/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace Directions.Arithmetic.Stair

namespace Graph

def firstHeight : ℝ := Real.exp (-Real.eulerMascheroniConstant) / 2

def position (α : ℝ) : ℝ := 1/(2-α)

/-- Both endpoints equal the same level unless the position is an integer. -/
def heights (α : ℝ) : Set ℝ :=
  Set.Icc (level ⌊position α⌋₊) (level (⌈position α⌉₊-1))

variable {α y r s : ℝ} {k : ℕ} {f : ℕ → ℕ}

theorem positive : 0 < firstHeight :=
  div_pos (Real.exp_pos _) (by norm_num)

theorem level_formula (k : ℕ) : level k = firstHeight / (k:ℝ) := by
  unfold level firstHeight
  ring

theorem edge_height (k : ℕ) : level k = firstHeight * (2-edge k) := by
  rw [level_formula]
  unfold edge
  ring

/-- After division by the first height, a vertical drop equals the preceding width. -/
theorem equal_width_drop (k : ℕ) :
    (level k - level (k+1))/firstHeight = edge (k+1)-edge k := by
  rw [edge_height, edge_height, div_eq_iff positive.ne']
  ring

theorem width (hk : 0 < k) :
    edge (k+1)-edge k = 1/((k:ℝ)*(k+1)) := by
  unfold edge
  push_cast
  have hp : (0:ℝ)<k := by exact_mod_cast hk
  field_simp
  ring

theorem pos_gt (ha : 1<α) (hb : α<2) : 1 < position α := by
  unfold position
  rw [lt_div_iff₀ (by linarith : 0<2-α)]
  linarith

theorem recover (α : ℝ) : 2-1/position α = α := by
  rw [position,one_div_one_div]
  ring

theorem at_edge (k : ℕ) : position (edge k) = (k:ℝ) := by
  unfold position edge
  rw [sub_sub_cancel,one_div_one_div]

theorem position_lt (hk : 0<k) (hr : (k:ℝ)<position α) : edge k < α := by
  have h := one_div_lt_one_div_of_lt (show (0:ℝ)<k by exact_mod_cast hk) hr
  unfold edge
  linarith only [recover α,h]

theorem position_gt (hp : 0<position α) (hr : position α<(k:ℝ)) : α < edge k := by
  have h := one_div_lt_one_div_of_lt hp hr
  unfold edge
  linarith only [recover α,h]

theorem height_at_edge (k : ℕ) :
    heights (edge (k+1)) = Icc (level (k+1)) (level k) := by
  rw [heights,at_edge,Nat.floor_natCast,Nat.ceil_natCast,Nat.add_sub_cancel]

theorem point_limit {g : ℕ → ℝ} (h : Tendsto g atTop (𝓝 r)) :
    MapClusterPt y atTop g ↔ y ∈ Icc r r := by
  constructor
  · exact closed_interval (fun _ ha => h.eventually (lt_mem_nhds ha))
      (fun _ hb => h.eventually (gt_mem_nhds hb))
  · rintro ⟨h₁,h₂⟩
    rw [le_antisymm h₂ h₁]
    exact h.mapClusterPt

/-- Uniform cluster-set formula, conditional only on the existing finite law. -/
theorem formula (hf : Law f α) (ha : 1<α) (hb : α<2) :
    MapClusterPt y atTop (scaled f) ↔ y ∈ heights α := by
  have hp := pos_gt ha hb
  have h0 : 0 < position α := zero_lt_one.trans hp
  let k := ⌊position α⌋₊
  have hk : 1 ≤ k := Nat.le_floor (by simpa using hp.le)
  have hl : (k:ℝ) ≤ position α := Nat.floor_le h0.le
  have hu : position α < ((k+1:ℕ):ℝ) := by
    simpa [k] using Nat.lt_floor_add_one (position α)
  rcases hl.eq_or_lt with he|he
  · obtain ⟨j,hj⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
    have hj' : 0 < j := by
      by_contra! ht
      have h1 : k=1 := by omega
      rw [h1,Nat.cast_one] at he
      exact hp.ne he
    have hα : α = edge (j+1) := by
      calc α = 2-1/position α := (recover α).symm
           _ = edge (j+1) := by rw [←he,hj]; rfl
    rw [hα] at hf ⊢
    rw [height_at_edge]
    exact hf.cluster hj'
  · have hc : ⌈position α⌉₊ = k+1 := by
      apply (Nat.ceil_eq_iff (by omega : k+1≠0)).mpr
      rw [Nat.add_sub_cancel]
      exact ⟨he,hu.le⟩
    rw [heights,hc,Nat.add_sub_cancel]
    exact point_limit (hf.step hk (position_lt hk he) (position_gt h0 hu))

theorem convex (ha : 1<α) (hb : α<2) :
    MapClusterPt y atTop (scaled (sequence ConvexCount α)) ↔ y ∈ heights α :=
  formula (lawConvex ha.le hb) ha hb

theorem broad (ha : 1<α) (hb : α<2) :
    MapClusterPt y atTop (scaled (sequence BroadCount α)) ↔ y ∈ heights α :=
  formula (lawBroad ha.le hb) ha hb

/-- The standard staircase in the two reciprocal coordinates. -/
def cell (r : ℝ) := Icc ((⌈r⌉₊:ℝ)-1) (⌊r⌋₊:ℝ)

theorem index_pos (hr : 1<r) : 1 ≤ ⌊r⌋₊ ∧ 1 < ⌈r⌉₊ := by
  constructor
  · exact Nat.le_floor (by simpa using hr.le)
  · have h : (1:ℝ) < ↑⌈r⌉₊ := hr.trans_le (Nat.le_ceil r)
    exact_mod_cast h

theorem reciprocal (ha : 1<α) (hb : α<2) (hy : 0<y) :
    y ∈ heights α ↔ firstHeight/y ∈ cell (position α) := by
  obtain ⟨hf,hc⟩ := index_pos (pos_gt ha hb)
  have hf' : (0:ℝ) < ⌊position α⌋₊ := by exact_mod_cast (show 0 < ⌊position α⌋₊ by omega)
  have hc' : (0:ℝ) < ↑(⌈position α⌉₊-1) := by exact_mod_cast (show 0 < ⌈position α⌉₊-1 by omega)
  rw [heights,cell,mem_Icc,mem_Icc,level_formula,level_formula,
    div_le_iff₀ hf',le_div_iff₀ hc',le_div_iff₀ hy,div_le_iff₀ hy,
    Nat.cast_sub (by omega : 1 ≤ ⌈position α⌉₊),Nat.cast_one]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith⟩

/-- Inverting the graph exchanges the floor and ceiling, with a unit offset. -/
theorem inverse (hr : 0≤r) (hs : 0≤s) :
    s ∈ cell r ↔ r ∈ Icc (⌈s⌉₊:ℝ) ((⌊s⌋₊:ℝ)+1) := by
  have h₁ : s ≤ (⌊r⌋₊:ℝ) ↔ (⌈s⌉₊:ℝ) ≤ r :=
    Nat.ceil_le.symm.trans (Nat.le_floor_iff hr)
  have h₂ : (⌈r⌉₊:ℝ)-1 ≤ s ↔ r ≤ (⌊s⌋₊:ℝ)+1 := by
    rw [sub_le_iff_le_add,← Nat.le_floor_iff (by linarith : 0≤s+1),
      Nat.floor_add_one hs, Nat.ceil_le,Nat.cast_add,Nat.cast_one]
  rw [cell,mem_Icc,mem_Icc,h₁,h₂,and_comm]

theorem translate (hr : 0 ≤ r) :
    s+1 ∈ cell (r+1) ↔ s ∈ cell r := by
  rw [cell,cell,mem_Icc,mem_Icc,Nat.ceil_add_one hr,Nat.floor_add_one hr]
  push_cast
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩

/-- All direction ratios consistent with one given positive height. -/
theorem recover_budget (ha : 1<α) (hb : α<2) (hy : 0<y) :
    y ∈ heights α ↔ position α ∈
      Icc (⌈firstHeight/y⌉₊:ℝ) ((⌊firstHeight/y⌋₊:ℝ)+1) := by
  rw [reciprocal ha hb hy]
  exact inverse (le_trans zero_le_one (pos_gt ha hb).le) (div_pos positive hy).le

/-- In the original variables a single fractional-linear transformation
takes the whole graph to its next step, including all jump intervals. -/
theorem next (ha : 1<α) (hb : α<2) (hy : 0<y) :
    firstHeight*y/(firstHeight+y) ∈ heights ((4-α)/(3-α)) ↔ y ∈ heights α := by
  have hp := positive
  have ht : 0 < 3-α := by linarith
  have hu : 0 < 2-α := by linarith
  have h₁ : 1 < (4-α)/(3-α) := (lt_div_iff₀ ht).mpr (by linarith)
  have h₂ : (4-α)/(3-α) < 2 := (div_lt_iff₀ ht).mpr (by linarith)
  have h₃ : 0 < firstHeight*y/(firstHeight+y) := by positivity
  have p : position ((4-α)/(3-α)) = position α + 1 := by
    unfold position
    rw [show 2 - (4-α)/(3-α) = (2-α)/(3-α) by field_simp; ring]
    field_simp
    ring
  have q : firstHeight/(firstHeight*y/(firstHeight+y)) = firstHeight/y+1 := by
    field_simp
  rw [reciprocal h₁ h₂ h₃, reciprocal ha hb hy, p, q]
  exact translate (le_trans zero_le_one (pos_gt ha hb).le)

theorem band (hr : 0≤r) (h : s ∈ cell r) : r-1 ≤ s ∧ s ≤ r :=
  ⟨(sub_le_sub_right (Nat.le_ceil r) 1).trans h.1, h.2.trans (Nat.floor_le hr)⟩

/-- The whole graph sits between two elementary curves in the original axes. -/
theorem envelope (ha : 1<α) (hb : α<2) (h : y ∈ heights α) :
    2-α ≤ y/firstHeight ∧ y/firstHeight ≤ (2-α)/(α-1) := by
  have hp := pos_gt ha hb
  have hf := (index_pos hp).1
  have hy : 0<y := by
    have hl := h.1
    rw [level_formula] at hl
    exact lt_of_lt_of_le (div_pos positive (by exact_mod_cast (show 0 < ⌊position α⌋₊ by omega))) hl
  obtain ⟨h₁,h₂⟩ := band (by linarith : 0 ≤ position α) ((reciprocal ha hb hy).mp h)
  have h₃ : 0 < 2-α := by linarith
  have h₄ : 0 < α-1 := by linarith
  unfold position at h₁ h₂
  rw [div_le_div_iff₀ hy h₃] at h₂
  rw [sub_le_iff_le_add,div_le_iff₀ h₃] at h₁
  have h₅ := mul_le_mul_of_nonneg_right h₁ hy.le
  rw [one_mul y, add_mul, add_mul, mul_right_comm (firstHeight/y) (2-α) y,
    div_mul_cancel₀ _ hy.ne'] at h₅
  rw [le_div_iff₀ positive, div_le_div_iff₀ positive h₄]
  constructor <;> linarith

end Graph
end Directions.Arithmetic.Stair
