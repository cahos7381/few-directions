/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.PatchTable
public import Power31.Angular.LogRich

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

open Wiring

theorem at_least_one (P : Finset ℂ) {x y : ℂ} (hy : y ∈ P) (hne : x ≠ y) :
    1 ≤ Rich.occupancy P x y :=
  (show 0 < (P.filter fun z => code (z-x) = code (y-x)).card from
    card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩).trans_le (Rich.mate_count P hne)

theorem occupancy_flip (P : Finset ℂ) (x y : ℂ) :
    Rich.occupancy P y x = Rich.occupancy P x y := by
  unfold Rich.occupancy
  simp only [Set.insert_comm y x]

namespace Table

def points (T : Table) := T.X ∪ T.Y

def mult (T : Table) (i : ℕ) := (Rich.occupancy T.points (T.x i) (T.y i) : ℝ)

def N (T : Table) := max T.X.card T.Y.card

def small (T : Table) := min T.X.card T.Y.card

structure On (T : Table) (P : Finset ℂ) (C : ℕ) : Prop where
  patch : Angles.Patch P T.X T.Y C
  truth : ∀ i, T.f i = Directions.slope (T.x i) (T.y i)
  clean : Rank.Projection.Clean P

variable {T : Table} {P X Y : Finset ℂ} {C B : ℕ} {i j : ℕ} {x y : ℂ}

theorem Realizes.on (h : T.Realizes P X Y) (hp : Angles.Patch P X Y C)
    (hc : Rank.Projection.Clean P) : T.On P C :=
  ⟨by rwa [h.rows,h.cols], h.truth,hc⟩

theorem card_M (T : Table) : T.M = T.N*T.small := by
  unfold M N small
  rcases le_total T.X.card T.Y.card with h|h
  · rw [max_eq_right h,min_eq_left h,Nat.mul_comm]
  rw [max_eq_left h,min_eq_right h]

theorem small_pos (T : Table) : 0 < T.small := lt_min T.posX T.posY

theorem small_N (T : Table) : T.small ≤ T.N := le_trans (min_le_left ..) (le_max_left ..)

theorem N_pos (T : Table) : 0 < T.N := T.small_pos.trans_le T.small_N

theorem left_point (T : Table) (i : ℕ) : T.x i ∈ T.points := mem_union_left _ (T.left i)

theorem right_point (T : Table) (i : ℕ) : T.y i ∈ T.points := mem_union_right _ (T.right i)

theorem neq (T : Table) (i : ℕ) : T.x i ≠ T.y i := by
  intro h
  have ht := T.apart (T.left i) (T.right i)
  rw [h,sub_self] at ht
  exact lt_irrefl _ ht

theorem edge_off (T : Table) (i : ℕ) : T.edge i ∈ T.points.offDiag :=
  mem_offDiag.mpr ⟨T.left_point i,T.right_point i,T.neq i⟩

theorem On.incl (h : T.On P C) : T.points ⊆ P := union_subset h.patch.left h.patch.right

theorem On.edge (h : T.On P C) (i : ℕ) :
    Wiring.Edge P (T.label P i) (T.x i) (T.y i) :=
  ⟨h.incl (T.left_point i),h.incl (T.right_point i),T.neq i,rfl⟩

theorem On.tilt (h : T.On P C) (i : ℕ) :
    Wiring.tilt P (T.label P i) = T.f i := (h.edge i).tilt_eq.trans (h.truth i).symm

theorem On.index (h : T.On P C) (i : ℕ) : T.label P i < (slopeSet P).card :=
  Grid.rank_lt (h.edge i).mem

theorem On.labels (h : T.On P C) : Monotone (T.label P) := by
  intro i j hij
  have hu := T.mono hij
  rw [h.truth i,h.truth j] at hu
  exact Grid.rank_mono _ hu

theorem On.wrap (h : T.On P C) (i : ℕ) :
    code (T.y i - T.x i) = Directions.wrap (Wiring.tilt P (T.label P i)) :=
  Angles.tick_wrap h.clean (h.incl (T.left_point i)) (h.incl (T.right_point i)) (T.neq i)

theorem On.domX (h : T.On P C) : Dominates T.M (T.label P) T.mult T.x := by
  intro i _
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card_of_injOn T.y ?_ ?_) (Rich.mate_count T.points (T.neq i))
  · intro j hj
    obtain ⟨_,hx,he⟩ := mem_filter.mp hj
    apply mem_filter.mpr
    exact ⟨T.right_point j,by rw [←hx,h.wrap,hx,h.wrap,he]⟩
  intro j hj k hk hy
  obtain ⟨hj,hx,_⟩ := mem_filter.mp hj
  obtain ⟨hk,hx',_⟩ := mem_filter.mp hk
  exact T.unique hj hk (hx.trans hx'.symm) hy

theorem On.domY (h : T.On P C) : Dominates T.M (T.label P) T.mult T.y := by
  intro i _
  unfold mult
  rw [←occupancy_flip]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card_of_injOn T.x ?_ ?_) (Rich.mate_count T.points (T.neq i).symm)
  · intro j hj
    obtain ⟨_,hy,he⟩ := mem_filter.mp hj
    apply mem_filter.mpr
    refine ⟨T.left_point j,?_⟩
    have hu : code (T.y j - T.x j) = code (T.y i - T.x i) := by rw [h.wrap,h.wrap,he]
    rw [hy] at hu
    rw [code_sub_swap (T.x j),code_sub_swap (T.x i)]
    exact hu
  intro j hj k hk hx
  obtain ⟨hj,hy,_⟩ := mem_filter.mp hj
  obtain ⟨hk,hy',_⟩ := mem_filter.mp hk
  exact T.unique hj hk hx (hy.trans hy'.symm)

theorem On.log_sum (h : T.On P C) (hb : LineBound P B) (hB : B^2 ≤ T.small) :
    ∑ i ∈ range T.M, Real.log (T.mult i) ≤ 2313*(T.points.card:ℝ)^2 := by
  have hu : T.small ≤ T.points.card := (min_le_left ..).trans (card_le_card subset_union_left)
  have hc : ∀ e ∈ T.points.offDiag, e.1.re ≠ e.2.re := by
    intro e he
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp he
    exact h.clean.re_ne (h.incl hx) (h.incl hy) hne
  refine le_trans ?_ (log_occupancy (hb.mono h.incl) (hB.trans hu) hc)
  have hv := sum_le_sum_of_subset_of_nonneg
    (f:=fun e => Real.log (Rich.occupancy T.points e.1 e.2))
    (show (range T.M).image T.edge ⊆ T.points.offDiag from by
      intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact T.edge_off i)
    (by
      intro e he _
      obtain ⟨_,hy,hne⟩ := mem_offDiag.mp he
      exact Real.log_nonneg (by exact_mod_cast at_least_one T.points hy hne))
  rw [sum_image T.injective] at hv
  exact hv

end Table

end Directions.BandGap.Lift.Polar
