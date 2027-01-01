/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.TotalCharge
public import Power31.Angular.OrdinalRate
public import Power31.Angular.VelocityMarks

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

namespace Table

def E (T : Table) (a n : ℕ) := T.rows.discrepancy a n + T.cols.discrepancy a n

def typical (T : Table) (P : Finset ℂ) (K : ℝ) := regulars T.M (T.charge P) K

/-- A nonempty window of ranks with controlled distribution of the row degrees. -/
structure Sample (T : Table) (a n : ℕ) (H : ℝ) : Prop where
  valid : a+n ≤ T.M
  pos : 0 < n
  cap : 1 ≤ H
  balanced : Balanced T.X T.x a n H

/-- A small largest atom on the scale of this window. -/
def Fine (T : Table) (a n : ℕ) (ε : ℝ) : Prop :=
  ∀ s : ℝ, hits (fun i => T.f i = s) a n ≤ ε*n

variable {T : Table} {P : Finset ℂ} {C B k b d i a n A : ℕ} {K H ε : ℝ}

theorem E_nonneg (T : Table) (a n : ℕ) : 0 ≤ T.E a n :=
  add_nonneg (T.rows.nonneg ..) (T.cols.nonneg ..)

theorem row_E (T : Table) (a n : ℕ) : T.rows.discrepancy a n ≤ T.E a n :=
  le_add_of_nonneg_right (T.cols.nonneg ..)

theorem col_E (T : Table) (a n : ℕ) : T.cols.discrepancy a n ≤ T.E a n :=
  le_add_of_nonneg_left (T.rows.nonneg ..)

theorem typical_sub (T : Table) (P : Finset ℂ) (K : ℝ) : T.typical P K ⊆ range T.M :=
  filter_subset ..

theorem On.loss (h : T.On P C) (hb : LineBound P B) (hB : B^2 ≤ T.small) (hK : 0 ≤ K) :
    K * ((range T.M \ T.typical P K).card : ℝ) ≤ 2 * ((10000*C+1:ℝ)*T.M) :=
  (maximal_rank T.M (T.charge P) (fun _ hi => zero_le_one.trans (h.positive hi)) hK).trans
    (mul_le_mul_of_nonneg_left (h.bound hb hB) (by norm_num))

theorem On.rate (h : T.On P C) (ha : Real.exp K ≤ A) (hi : i ∈ T.typical P K) :
    Comparable T.M T.N A (T.label P) i := by
  have hu : RegularAt T.M (toll T.N (T.label P) T.mult) K i := (mem_filter.mp hi).2
  exact hu.comparable (X:=T.X) (fun j _ => T.left j) h.domX h.labels (le_max_left ..) ha

theorem On.sample (h : T.On P C) (hK : 0 ≤ K) (hv : a+n ≤ T.M) (hN : T.N ≤ n)
    (hi : (T.typical P K ∩ bar a n).Nonempty) : T.Sample a n (densityCap K) := by
  obtain ⟨i,hi⟩ := hi
  obtain ⟨hj,hm⟩ := mem_inter.mp hi
  have hu : RegularAt T.M (toll T.N (T.label P) T.mult) K i := (mem_filter.mp hj).2
  exact ⟨hv,T.N_pos.trans_le hN,cap_one hK,hu.balanced hK
    (fun j _ => T.left j) h.domX h.labels (le_max_left ..) hv hN hm⟩

theorem On.fine (h : T.On P C) (hb : LineBound P B) (hv : a+n ≤ T.M)
    (he : B*(T.N:ℝ) ≤ ε*n) : T.Fine a n ε := by
  intro s
  have hc := (card_le_card (filter_subset_filter _ (bar_sub hv))).trans (h.atom hb s)
  refine le_trans ?_ he
  unfold hits
  exact_mod_cast hc

/-- All rank levels and all velocity resolutions have one square budget,
also for the odd enlarged windows used in the geometric argument. -/
theorem On.budget (h : T.On P C) (hb : LineBound P B) (hB : B^2 ≤ T.small)
    (hk : Odd k) (hn : T.N ≤ b) (d : ℕ) :
    bank T.M k b d (energy T.E) ≤
      24704*k*((10000*C+1:ℝ)*T.M) := by
  have hp := T.N_pos.trans_le hn
  have hx := T.rows.budget (N:=T.N) T.pos hk hp h.domX h.labels (le_max_left ..) hn d
  have hy := T.cols.budget (N:=T.N) T.pos hk hp h.domY h.labels (le_max_right ..) hn d
  have hk' : 0 < k := by have := Nat.odd_iff.mp hk;omega
  refine le_trans (bank_mono (U:=fun a n => 2 *
    (energy T.rows.discrepancy a n + energy T.cols.discrepancy a n)) hk' hp ?_) ?_
  · intro a n _ _
    unfold energy E
    linarith only [mul_nonneg (Nat.cast_nonneg n (α:=ℝ))
      (sq_nonneg (T.rows.discrepancy a n - T.cols.discrepancy a n))]
  rw [bank_mul,bank_add]
  have hu := mul_le_mul_of_nonneg_left (h.bound hb hB) (Nat.cast_nonneg k (α:=ℝ))
  unfold charge at hu
  linarith only [hx,hy,hu]

end Table

end Directions.BandGap.Lift.Polar
