module

public import Directions.Staircase.Stair28Cluster

/-!
# The complete staircase and its cluster intervals

For convex-position realizations the steps extend throughout the
open interval (1,2). The larger collection allows the directions in
a number-field frame and a sufficiently large convex subconfiguration.
For arbitrary planar realizations no extra geometry is required at the
first jump. All the results include the analytic number theory.
-/

@[expose] public section
noncomputable section

open Finset Complex Filter
open scoped Classical Topology

namespace Directions
open Arithmetic Arithmetic.Stair

local notation "κ" => Real.exp (-Real.eulerMascheroniConstant)
variable {α x : ℝ} {k n M Q : ℕ}

/-- Every admissible layer count contributes an interval. The common
minimum is attained with coordinates on an ellipse. -/
theorem jamison_staircase_minimum (hn : 60000000000000 ≤ n) (hM : n ≤ M)
    (hm : M+7≤2*n) :
    ∃ h, Allowed n M h ∧ (∀ t, Allowed n M t → h.totient≤t.totient) ∧
      2*(h.totient/2)=h.totient ∧
      IsLeast {d | HasBudget BroadCount n M d} (h.totient/2) ∧
      IsLeast {d | HasBudget ConvexCount n M d} (h.totient/2) ∧
      IsLeast {d | HasBudget EllipseCount n M d} (h.totient/2) := by
  obtain ⟨hb,h,hw,he,hmin⟩ := solve inclBroad (redBroad hn hm) (by omega) hM hm
  obtain ⟨hc,-⟩ := solve inclConvex (redConvex hn hm) (by omega) hM hm
  rw [convex_broad hn hM hm] at hc
  rw [show least BroadCount n M=h.totient/2 by omega] at hb hc
  refine ⟨h,hw,hmin,by omega,hb,hc,(hw.attain (by omega) hm).1,?_⟩
  rintro d ⟨K,hK,hd,m,hl,ha⟩
  exact hb.2 (show HasBudget BroadCount n M d from ⟨K,hK,hd,m,hl,inclBroad ha⟩)

/-- The entire sequence of open steps for convex sets and for configurations
having a large convex subset. -/
theorem jamison_staircase (hk : 0<k) (ha : edge k < α) (hb : α < edge (k+1)) :
    Tendsto (scaled (sequence ConvexCount α)) atTop (𝓝 (κ/(2*k))) ∧
      Tendsto (scaled (sequence BroadCount α)) atTop (𝓝 (κ/(2*k))) := by
  have h₁ := (edge_one hk).trans ha.le
  have h₂ := hb.trans (edge_less (by omega))
  rw [←level_eq]
  exact ⟨(lawConvex h₁ h₂).step hk ha hb,(lawBroad h₁ h₂).step hk ha hb⟩

theorem jamison_staircase_cluster (hk : 0<k) :
    (MapClusterPt x atTop (scaled (sequence ConvexCount (edge (k+1)))) ↔
      x ∈ Set.Icc (κ/(2*(k+1:ℕ))) (κ/(2*k))) ∧
    (MapClusterPt x atTop (scaled (sequence BroadCount (edge (k+1)))) ↔
      x ∈ Set.Icc (κ/(2*(k+1:ℕ))) (κ/(2*k))) := by
  have h₁ := edge_one (by omega : 0<k+1)
  have h₂ := edge_less (by omega : 0<k+1)
  rw [←level_eq,←level_eq]
  exact ⟨(lawConvex h₁ h₂).cluster hk,(lawBroad h₁ h₂).cluster hk⟩

/-- The complete cluster set on n=(k+1)(b+Qj). Only primes dividing
Q and not dividing b can raise the lower endpoint. -/
theorem jamison_staircase_progression (hk : 0<k) (hQ : 0<Q) (b : ℕ) :
    (MapClusterPt x atTop (atJump k Q b (sequence ConvexCount (edge (k+1)))) ↔
      x ∈ Set.Icc (min (level k) (base (k+1) Q b)) (level k)) ∧
    (MapClusterPt x atTop (atJump k Q b (sequence BroadCount (edge (k+1)))) ↔
      x ∈ Set.Icc (min (level k) (base (k+1) Q b)) (level k)) := by
  have h₁ := edge_one (by omega : 0<k+1)
  have h₂ := edge_less (by omega : 0<k+1)
  exact ⟨(lawConvex h₁ h₂).progression hk hQ b,(lawBroad h₁ h₂).progression hk hQ b⟩

/-- For arbitrary planar general position, every value between the two
extremal constants is attained as a subsequential limit. -/
theorem jamison_degree_cluster :
    MapClusterPt x atTop (scaledDegree (3/2)) ↔ x ∈ Set.Icc (κ/4) (κ/2) := by
  have h := (lawField (by norm_num [edge] : 1≤edge (1+1))
    (by norm_num [edge])).cluster (x:=x) (by decide : 0<1)
  rw [show edge (1+1)=3/2 by norm_num [edge],level_eq,level_eq] at h
  norm_num at h
  exact h

theorem jamison_degree_cluster_progression (hQ : 0<Q) (b : ℕ) :
    MapClusterPt x atTop (evenDegree Q b) ↔
      x ∈ Set.Icc (criticalConstant κ Q b) (κ/2) := by
  have h := (lawField (by norm_num [edge] : 1≤edge (1+1))
    (by norm_num [edge])).progression (x:=x) (by decide : 0<1) hQ b
  rw [show edge (1+1)=3/2 by norm_num [edge],level_eq] at h
  unfold base at h
  norm_num at h
  norm_num [criticalConstant]
  exact h

theorem jamison_degree_plateau (ha : 3/2 < α) (hb : α<69880/45961) :
    Tendsto (scaledDegree α) atTop (𝓝 (κ/4)) ∧
      Tendsto (scaled (sequence FrameCount α)) atTop (𝓝 (κ/4)) := by
  have he : edge 2 < α := by norm_num [edge];linarith
  have hu : α<edge (2+1) := by norm_num [edge];linarith
  have hn : 1≤α := by linarith
  have h := And.intro ((lawField hn hb).step (by decide : 0<2) he hu)
    ((lawFrame hn hb).step (by decide : 0<2) he hu)
  rw [level_eq] at h
  norm_num at h
  exact h

end Directions
