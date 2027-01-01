/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.PullBounds

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {a n i : ℕ} {r t : ℝ}

/-- Positive-width tests near any desired interior rank, with all rounding
absorbed by the same precision. -/
theorem target (a : ℕ) (ht : 1/3 ≤ t ∧ t ≤ 2/3)
    (hr : 0 < r) (hr' : r ≤ 1/10) (hn : 1 ≤ r*n) :
    ∃ b m, Inside a n b m ∧ r*n ≤ m ∧
      ∀ i ∈ bar b m, |((i:ℝ)-a)/n - t| ≤ r := by
  have hn' : (0:ℝ) < n := pos_of_mul_pos_right (zero_lt_one.trans_le hn) hr.le
  let q := ⌊t*n⌋₊
  let m := ⌊r*n⌋₊+1
  have hq : (q:ℝ) ≤ t*n := Nat.floor_le (mul_nonneg (by linarith) hn'.le)
  have hq' : t*n < (q:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : r*n ≤ m := by unfold m; rw [Nat.cast_add,Nat.cast_one]; exact (Nat.lt_floor_add_one _).le
  have hm' : (m:ℝ) ≤ r*n + 1 := by
    unfold m
    rw [Nat.cast_succ]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have hv : q+m ≤ n := by
    have h : (q:ℝ)+m ≤ n := by
      linarith only [hq,hm',hn,mul_le_mul_of_nonneg_right
        (show t+2*r ≤ 1 by linarith) hn'.le]
    exact_mod_cast h
  refine ⟨a+q,m,⟨by omega,by omega⟩,hm,?_⟩
  intro i hi
  obtain ⟨hl,hu⟩ := mem_bar.mp hi
  have h₁ : (a:ℝ)+q ≤ i := by exact_mod_cast hl
  have h₂ : (i:ℝ)+1 ≤ a+q+(m:ℝ) := by exact_mod_cast (show i+1 ≤ a+q+m from hu)
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hn']
    linarith only [hq',h₁,hn]
  rw [sub_le_iff_le_add,div_le_iff₀ hn']
  linarith only [h₂,hq,hm']

namespace Table

variable {T : Table} {b m i j l : ℕ} {H δ h : ℝ}

theorem Normal.target (hn : T.Normal a n) (ht : 1/3 ≤ t ∧ t ≤ 2/3)
    (hr : 0 < r) (hr' : r ≤ 1/10) (hN : 1 ≤ r*n) :
    ∃ b m, Inside a n b m ∧ r*n ≤ m ∧
      ∀ i ∈ bar b m, |T.f i - t| ≤ flat T.f a n + r := by
  obtain ⟨b,m,hi,hj,hk⟩ := Polar.target a ht hr hr' hN
  refine ⟨b,m,hi,hj,?_⟩
  intro i h'
  obtain ⟨hl,hu⟩ := mem_bar.mp (hi.sub h')
  exact (abs_sub_le _ (((i:ℝ)-a)/n) _).trans (add_le_add (hn.rank hl hu.le) (hk i h'))

/-- A row comparison with prescribed translation up to an arbitrarily
small fixed tolerance. -/
structure Shift (T : Table) (a n l : ℕ) (H δ h : ℝ) (i j : ℕ) : Prop where
  pair : T.Pair a n l H i j
  normal : T.Normal a n
  small : |h| ≤ 1/40
  precise : 20*δ ≤ 1/40
  level : discount l ≤ δ
  phase : |T.f i - T.f j - h| ≤ 4*δ

theorem Sample.shift (hs : T.Sample a n H) (hn : T.Normal a n)
    (hδ : 0 < δ) (ht : 20*δ ≤ 1/40) (hN : 1 ≤ δ*n)
    (hflat : flat T.f a n ≤ δ) (hl : discount l ≤ δ)
    (he : 200*T.E a n ≤ δ*discount l) (hh : |h| ≤ 1/40) :
    ∃ i j, T.Shift a n l H δ h i j := by
  have hd : δ ≤ 1/10 := by linarith
  have ha : 1/3 ≤ 1/2-h ∧ 1/2-h ≤ 2/3 := by constructor <;> linarith [abs_le.mp hh]
  obtain ⟨b,m,hb,hm,hi⟩ := hn.target (t:=1/2) (by norm_num) hδ hd hN
  obtain ⟨b',m',hb',hm',hj⟩ := hn.target ha hδ hd hN
  obtain ⟨i,hi',j,hj',hp⟩ := hs.pair hδ he hb hm hb' hm'
  refine ⟨i,j,hp,hn,hh,ht,hl,?_⟩
  rw [abs_le]
  constructor <;> linarith only [hflat,abs_le.mp (hi i hi'),abs_le.mp (hj j hj')]

end Table

end Directions.BandGap.Lift.Polar
