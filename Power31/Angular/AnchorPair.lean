/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.ReadyRows

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

namespace Table
variable {T : Table} {a n b m b' m' l i j : ℕ} {H δ : ℝ}

theorem Sample.meet (h : T.Sample a n H) (hd : 0 < δ)
    (he : 200*T.E a n ≤ δ*discount l) (hb : Inside a n b m) (hm : δ*n ≤ m)
    (P : ℂ × ℕ → Prop) (hp : T.cols.count l P a n ≤ (1/2:ℝ)*n) :
    ∃ i ∈ bar b m, T.lit a n l H i ∧ ¬P (T.cols.key l i) := by
  have hr := T.rows.count_upper _ hb h.pos
    ((mul_le_mul_of_nonneg_left (T.row_E a n) (by norm_num : (0:ℝ) ≤ 200)).trans he) hm
      (h.reject l)
  have hc := T.cols.count_upper _ hb h.pos
    ((mul_le_mul_of_nonneg_left (T.col_E a n) (by norm_num : (0:ℝ) ≤ 200)).trans he) hm hp
  have hh : (0:ℝ) < m := lt_of_lt_of_le (mul_pos hd (Nat.cast_pos.mpr h.pos)) hm
  by_contra! hf
  have hs : hits (T.lit a n l H) b m ≤ T.cols.count l P b m :=
    hits_imp fun _ hi hl => hf _ hi hl
  have ht : hits (T.lit a n l H) b m +
      T.rows.count l (T.denied a n l H) b m = m := hits_not (T.lit a n l H) b m
  linarith only [hr,hc,hs,ht,hh]

/-- Two rows through one column. Their velocities agree to the resolution
used in the rank tests. -/
structure Pair (T : Table) (a n l : ℕ) (H : ℝ) (i j : ℕ) : Prop where
  sample : T.Sample a n H
  fst : i ∈ bar a n
  snd : j ∈ bar a n
  ready : T.lit a n l H i
  ready' : T.lit a n l H j
  agree : T.cols.key l i = T.cols.key l j

theorem Pair.swap (h : T.Pair a n l H i j) : T.Pair a n l H j i :=
  ⟨h.sample,h.snd,h.fst,h.ready',h.ready,h.agree.symm⟩

theorem Pair.column (h : T.Pair a n l H i j) : T.y i = T.y j := congrArg Prod.fst h.agree

theorem Pair.close (h : T.Pair a n l H i j) :
    |T.v (T.x i) - T.v (T.x j)| ≤ discount l :=
  bin_close (T.normX _ (T.left i)).1 (T.normX _ (T.left j)).1 (congrArg Prod.snd h.agree)

theorem Sample.pair (h : T.Sample a n H) (hd : 0 < δ)
    (he : 200*T.E a n ≤ δ*discount l) (hb : Inside a n b m) (hm : δ*n ≤ m)
    (hb' : Inside a n b' m') (hm' : δ*n ≤ m') :
    ∃ i ∈ bar b m, ∃ j ∈ bar b' m', T.Pair a n l H i j := by
  let P := fun p => ∃ i ∈ bar b m, T.lit a n l H i ∧ T.cols.key l i = p
  have hp : (1/2:ℝ)*n < T.cols.count l P a n := by
    by_contra! hu
    obtain ⟨i,hi,hl,hf⟩ := h.meet hd he hb hm P hu
    exact hf ⟨i,hi,hl,rfl⟩
  have hc : T.cols.count l (fun p => ¬P p) a n ≤ (1/2:ℝ)*n := by
    have he' : T.cols.count l P a n + T.cols.count l (fun p => ¬P p) a n = n :=
      hits_not (fun i => P (T.cols.key l i)) a n
    linarith only [hp,he']
  obtain ⟨j,hj,hl,hf⟩ := h.meet hd he hb' hm' _ hc
  obtain ⟨i,hi,hl',he'⟩ := not_not.mp hf
  exact ⟨i,hi,j,hj,h,hb.sub hi,hb'.sub hj,hl',hl,he'⟩

end Table

end Directions.BandGap.Lift.Polar
