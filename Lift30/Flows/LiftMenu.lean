/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftSurvivors
public import Lift30.Flows.LiftShort

/-!
# Dictionaries of bounded multiplicity on a restricted label set
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Incidence

open MeasureTheory Topology Function Rank
open Directions.LatticeGap


variable {τ c : ℤ → ℝ} {g : Tail.Grid ℤ} {x y i j : ℤ} {B C N n : ℕ}
  {D : Finset ℂ} {F : ℤ → ℂ}

def legal (τ c : ℤ → ℝ) (B C N : ℕ) :=
  (Tail.axis N).filter fun i => ¬remote τ c 0 B i ∧ |c i| ≤ C

def dictionary (τ c : ℤ → ℝ) (B C N : ℕ) :=
  (legal τ c B C N).image (tag τ c)

def menu (τ c : ℤ → ℝ) (B C N : ℕ) (F : ℤ → ℂ) (p : ℂ) :=
  ({i ∈ legal τ c B C N | tag τ c i = p}).image F

theorem dict_subset (τ c : ℤ → ℝ) (B C N : ℕ) :
    dictionary τ c B C N ⊆ (Tail.axis N).image (tag τ c) :=
  image_mono _ (filter_subset ..)

theorem dict_height {p : ℂ} (hp : p ∈ dictionary τ c B C N) : |p.im| ≤ C := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact (mem_filter.mp hi).2.2

theorem dict_size (τ c : ℤ → ℝ) (B C N : ℕ) :
    (dictionary τ c B C N).card ≤ 2*N+1 :=
  (card_le_card (dict_subset ..)).trans (card_image_le.trans_eq (Tail.size_axis N))

theorem time_near (hi : i ∈ legal τ c B C N) (he : τ i = τ j) :
    j ∈ band B i := by
  refine mem_image.mpr ⟨j-i,?_,add_sub_cancel ..⟩
  rw [Tail.axis,mem_Icc,← abs_le]
  apply le_of_not_gt
  intro hh
  exact (mem_filter.mp hi).2.1 ⟨j-i,hh,.inl (by rw [add_sub_cancel,he])⟩

theorem menu_size {p : ℂ} (hp : p ∈ dictionary τ c B C N) :
    (menu τ c B C N F p).card ≤ 2*B+1 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  refine card_image_le.trans ((card_le_card ?_).trans (band_small B i))
  intro j hj
  exact time_near hi (congrArg Complex.re (mem_filter.mp hj).2.symm)

theorem menu_mem (hi : i ∈ legal τ c B C N) :
    F i ∈ menu τ c B C N F (tag τ c i) :=
  mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩,rfl⟩

theorem legal_of_good (hy : y ∈ Tail.axis n) (hxy : x ≠ y) (hj : g.hit x y ∈ Tail.axis N)
    (hc : |c (g.hit x y)| ≤ C)
    (he : y ∉ ban g n (unusual τ c 0 B N) x) : g.hit x y ∈ legal τ c B C N :=
  mem_filter.mpr ⟨hj,fun hh => ban_clear hy he hxy (mem_filter.mpr ⟨hj,hh⟩),hc⟩

theorem separate_times (hi : i ∈ legal τ c B C N) (hy : y ∈ Tail.axis n) (hne : x ≠ y)
    (he : y ∉ ban g n (band B i) x) : τ i ≠ τ (g.hit x y) :=
  fun hh => ban_clear hy he hne (time_near hi hh)

theorem Regular.bounds (h : Regular τ c) {W : ℕ} (hW : 0 < W)
    (B C k : ℕ) (hk : 0 < k) :
    ∀ᶠ n in atTop, Short (dictionary τ c B C (W*n)) (n/k) := by
  have hu : Tendsto (fun n => W*n) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hW) tendsto_id
  filter_upwards [hu.eventually (h.short C (W*k) (by positivity))] with n hn
  have he := hn _ (dict_subset τ c B C (W*n)) (fun _ hp => dict_height hp)
  rwa [Nat.mul_div_mul_left _ _ hW] at he

end Directions.BandGap.Lift.Incidence
