/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.Swing

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

namespace Table

def selected (T : Table) (a n l i : ℕ) := (bar a n).filter (T.zone l i)

def source (T : Table) (a n l i j : ℕ) (ρ s : ℝ) :=
  ∑ k ∈ T.selected a n l i, (ramp (s-ρ) (s+ρ) (T.f (T.across j k)) -
    T.pull i j (T.v (T.y k)) s)

def targetRow (T : Table) (a n l i : ℕ) (ρ s : ℝ) :=
  ∑ k ∈ T.selected a n l i, (ramp (s-ρ) (s+ρ) (T.f k) - s)

variable {T : Table} {a n l i j k : ℕ} {H δ h s d ρ : ℝ}

theorem selected_iff :
    k ∈ T.selected a n l i ↔ k ∈ bar a n ∧ T.zone l i k := mem_filter

theorem volume_card (T : Table) (a n l i : ℕ) :
    T.volume a n l i = (T.selected a n l i).card := rfl

theorem selected_edge (T : Table) (l i : ℕ) (hk : k ∈ T.selected a n l i) :
    T.x k = T.x i := ((T.zone_iff ..).mp (selected_iff.mp hk).2).1

theorem across_back (T : Table) (hv : a+n ≤ T.M) (j : ℕ) (hk : k ∈ T.selected a n l i) :
    T.across i (T.across j k) = k := by
  unfold across
  have he : T.y (T.idx (T.x j) (T.y k)) = T.y k := (T.across_spec j k).2.2
  rw [he,←T.selected_edge l i hk,T.at_idx (bar_sub hv (selected_iff.mp hk).1)]

theorem Shift.matched (u : T.Shift a n l H δ h i j) (hk : k ∈ T.selected a n l i)
    (hx : 1/4 ≤ T.f k ∧ T.f k ≤ 3/4) : T.across j k ∈ T.selected a n l j :=
  selected_iff.mpr ⟨u.into (selected_iff.mp hk).2 hx,u.pair.stays (selected_iff.mp hk).2⟩

theorem Shift.restrict (u : T.Shift a n l H δ h i j)
    (P : ℕ → ℝ) (hp : ∀ k, P k ≠ 0 → 1/4 ≤ T.f k ∧ T.f k ≤ 3/4) :
    (∑ k ∈ T.selected a n l i, P (T.across j k)) = ∑ k ∈ T.selected a n l j, P k := by
  let S := T.selected a n l i
  let V := T.selected a n l j
  have hv := u.pair.sample.valid
  have ho : (∑ k ∈ V, P k) = ∑ k ∈ V.filter (fun k => T.across i k ∈ S), P k := by
    symm
    apply sum_subset (filter_subset ..)
    intro k hk hf
    by_contra hh
    exact hf (mem_filter.mpr ⟨hk,u.swap.matched hk (hp k hh)⟩)
  have hi : (∑ k ∈ S, P (T.across j k)) =
      ∑ k ∈ S.filter (fun k => T.across j k ∈ V), P (T.across j k) := by
    symm
    apply sum_subset (filter_subset ..)
    intro k hk hf
    by_contra hh
    have hw := hp _ hh
    have hm := u.pair.stays (selected_iff.mp hk).2
    exact hf (mem_filter.mpr ⟨hk,selected_iff.mpr
      ⟨inside_of_between T.mono (by rw [u.normal.start];linarith)
        (by rw [u.normal.stop];linarith),hm⟩⟩)
  change (∑ k ∈ S, P (T.across j k)) = ∑ k ∈ V, P k
  rw [hi,ho]
  apply sum_nbij' (T.across j) (T.across i)
  · intro k hk
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hk',by rwa [T.across_back hv j hk]⟩
  · intro k hk
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hk',by rwa [T.across_back hv i hk]⟩
  · intro k hk
    exact T.across_back hv j (mem_filter.mp hk).1
  · intro k hk
    exact T.across_back hv i (mem_filter.mp hk).1
  exact fun _ _ => rfl

theorem source_swing (T : Table) (a n l i j : ℕ) (ρ s d : ℝ) :
    swing (T.source a n l i j ρ) s d =
      ∑ k ∈ T.selected a n l i, pulse ρ s d (T.f (T.across j k)) := by
  unfold source
  rw [swing_sum]
  apply sum_congr rfl
  intro k _
  rw [swing_sub,swing_pull,sub_zero]
  rfl

theorem target_swing (T : Table) (a n l i : ℕ) (ρ s d : ℝ) :
    swing (T.targetRow a n l i ρ) s d =
      ∑ k ∈ T.selected a n l i, pulse ρ s d (T.f k) := by
  unfold targetRow
  rw [swing_sum]
  apply sum_congr rfl
  intro k _
  unfold pulse swing
  ring

theorem Shift.swing_eq (u : T.Shift a n l H δ h i j) (hρ : 0 < ρ)
    (hb : ∀ t ∈ ({s-d,s,s+d} : Finset ℝ), inBand t ρ) :
    swing (T.source a n l i j ρ) s d = swing (T.targetRow a n l j ρ) s d := by
  rw [source_swing,target_swing]
  exact u.restrict (fun k => pulse ρ s d (T.f k)) (fun _ => pulse_support hρ hb)

end Table

end Directions.BandGap.Lift.Polar
