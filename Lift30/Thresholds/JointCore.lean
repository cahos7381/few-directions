/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedDual
public import Lift30.Thresholds.DropClasses
/-!
# General-position jump heights on a common sequence of orders
-/

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Drop.Joint

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n M t k j q p Q b : ℕ} {x y α : ℝ} {f : ℕ → ℕ}

/-- The first plateau height. -/
def scale : ℝ := Real.exp (-Real.eulerMascheroniConstant)/2

theorem scale_pos : 0<scale := by unfold scale;positivity

theorem level_formula (k : ℕ) : level k=scale/(k:ℝ) := by
  unfold level scale
  ring

local notation "A" => scale

def layerBudget (t q : ℕ) := (2*q-1)*t

def price (t q : ℕ) := degree (q*t) (layerBudget t q)

/-- The normalized general-position cost at the q-th jump, in units of A. -/
def Z (q t : ℕ) := scaledDegree (edge q) (q*t)/A

def LimitOf (u : ℕ → ℝ) (x : ℝ) : Prop :=
  ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (u ∘ s) atTop (𝓝 x)

theorem subsequence (u : ℕ → ℝ) : LimitOf u x ↔ MapClusterPt x atTop u := by
  constructor
  · rintro ⟨s,hs,h⟩
    exact MapClusterPt.of_comp hs.tendsto_atTop h.mapClusterPt
  exact MapClusterPt.tendsto_subseq

theorem seven (h : Five) : Seven := by
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun P hg hn hm => seven_of_alternatives hg hm (hN P hg hn (by omega))⟩

theorem synchronization (h : Five) :
    ∀ᶠ n : ℕ in atTop, ∀ M, n≤M →
      least FrameCount n M=degree n M ∧ least ConvexCount n M=degree n M ∧
      least EllipseCount n M=degree n M := by
  obtain ⟨N,hN⟩ := h.uniform_degree
  filter_upwards [eventually_ge_atTop N] with n hn
  intro M hm
  obtain ⟨_,hf,_,hc,he⟩ := hN n M hn hm
  exact ⟨hf.csInf_eq,hc.csInf_eq,he.csInf_eq⟩

theorem law (h : Five) (ha : 1≤α) (hb : α<2) :
    Law (fun n => degree n (Arithmetic.budget α n)) α := by
  filter_upwards [lawConvex ha hb,synchronization h] with n hn he
  change Stair.Optimal n _ (least ConvexCount n _) at hn
  rwa [(he _ (fit ha)).2.1] at hn

theorem jump_budget {q t : ℕ} (hq : 0 < q) :
    Arithmetic.budget (edge q) (q*t) = (2*q-1)*t := by
  have he : edge q * ((q*t:ℕ):ℝ) = (((2*q-1)*t:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 2*q)]
    push_cast
    unfold edge
    field_simp
  unfold Arithmetic.budget
  rw [he, Nat.floor_natCast]

theorem z_height (hq : 0<q) :
    Z q t=height (q*t) (price t q) := by
  unfold Z scaledDegree height price layerBudget scale
  rw [jump_budget hq]
  ring

theorem budget_id (t : ℕ) (hq : 0<q) : layerBudget t q+t=2*(q*t) := by
  have := Nat.le_mul_of_pos_left t hq
  unfold layerBudget
  rw [Nat.sub_mul,one_mul,mul_assoc]
  omega

def close (u v : ℕ → ℝ) := Tendsto (fun t => u t - v t) atTop (𝓝 0)

variable {u v w : ℕ → ℝ}

theorem close.trans (hu : close u v) (hv : close v w) : close u w := by
  unfold close at *
  simpa only [sub_add_sub_cancel, add_zero] using hu.add hv

theorem close.symm (hu : close u v) : close v u := by
  unfold close at *
  simpa only [neg_sub, neg_zero] using hu.neg

theorem close.cap (hu : close u v) (c : ℝ) :
    close (fun t => min c (u t)) (fun t => min c (v t)) := by
  rw [close, Metric.tendsto_nhds] at hu ⊢
  intro ε hε
  filter_upwards [hu ε hε] with t ht
  rw [Real.dist_eq, sub_zero] at ht ⊢
  exact (abs_min_sub_min_le_max c (u t) c (v t)).trans_lt
    (max_lt (by simpa using hε) ht)

theorem close.transfer {s : ℕ → ℕ} (hu : close u v)
    (hs : Tendsto s atTop atTop) (hv : Tendsto (fun i => v (s i)) atTop (𝓝 x)) :
    Tendsto (fun i => u (s i)) atTop (𝓝 x) := by
  unfold close at hu
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using (hu.comp hs).add hv

theorem slow_log (hk : 0 < k) :
    Tendsto (fun t : ℕ => loglog (k*t) - loglog t) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℕ => Real.log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun t : ℕ => Real.log k / Real.log t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have he := ((tendsto_const_nhds (x := (1:ℝ))).add hd).log (by norm_num)
  rw [add_zero, Real.log_one] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop 2] with t ht
  have h₀ : 0 < Real.log t := Real.log_pos (by exact_mod_cast ht)
  have h₁ : 0 < Real.log (↑(k*t) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < k*t from ht.trans (Nat.le_mul_of_pos_left t hk)))
  unfold loglog
  rw [← Real.log_div h₁.ne' h₀.ne', Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    add_div, div_self h₀.ne', add_comm]

def seed (t : ℕ) := loglog t * phiRatio t / 2

theorem common_seed (hk : 0 < k) :
    close (fun t => (k:ℝ) * value (k*t) t) seed := by
  rw [close, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, (Metric.tendsto_nhds.mp (slow_log hk)) ε hε]
    with t ht he
  rw [Real.dist_eq, sub_zero] at he ⊢
  have hp := phiRatio_nonneg t
  have hu : phiRatio t ≤ 1 := by
    unfold phiRatio
    exact (div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact_mod_cast Nat.totient_le t)
  rw [value_multiple hk ht, seed,
    show (k:ℝ)*(loglog (k*t)*phiRatio t/(2*k))-loglog t*phiRatio t/2 =
      (loglog (k*t) - loglog t) * (phiRatio t / 2) by field_simp,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ phiRatio t / 2)]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (by linarith)) he

def ceilingCost (k : ℕ) := ((k+1:ℕ):ℝ) * level k
def measured (k : ℕ) (f : ℕ → ℕ) (t : ℕ) :=
  ((k+1:ℕ):ℝ) * scaled f ((k+1)*t)

/-- The old windows contribute the ceiling. The new order is the only way
to make the cost appreciably smaller. -/
theorem clipping (hk : 0 < k) (hf : Law f (edge (k+1))) :
    close (measured k f) (fun t => min (ceilingCost k) (seed t)) := by
  have hk' : 0 < k+1 := by omega
  apply close.trans _ ((common_seed hk').cap (ceilingCost k))
  rw [close, Metric.tendsto_nhds]
  intro ε hε
  let q : ℝ := ((k+1:ℕ):ℝ)
  have hq : 0 < q := by unfold q; positivity
  have he : 0 < ε/q := by positivity
  have hu := (mulTop hk').eventually (hf.upper hk (edge_mono hk)
    (show level k < level k + ε/q by linarith))
  have hl := hf.single hk (show level k - ε/q < level k by linarith)
  filter_upwards [hu,hl,hf.jumpUpper hk'] with t ht hh hv
  rw [Real.dist_eq, sub_zero]
  change |q * scaled f ((k+1)*t) -
    min (q * level k) (q * value ((k+1)*t) t)| < ε
  rw [← mul_min_of_nonneg _ _ hq.le, ← mul_sub, abs_mul, abs_of_pos hq,
    mul_comm, ← lt_div_iff₀ hq, abs_lt]
  constructor
  · rcases hh with hh | hh
    · linarith [min_le_left (level k) (value ((k+1)*t) t)]
    linarith [min_le_right (level k) (value ((k+1)*t) t)]
  rw [sub_lt_iff_lt_add', ← sub_lt_iff_lt_add, lt_min_iff]
  exact ⟨by linarith,by linarith⟩

def signal (k t : ℕ) := ((k+1:ℕ):ℝ) * scaledDegree (edge (k+1)) ((k+1)*t)

theorem signal_formula (h : Five) (hk : 0<k) :
    close (signal k) (fun t => min (ceilingCost k) (seed t)) := by
  have he : signal k=measured k (fun n => degree n (Arithmetic.budget (edge (k+1)) n)) := rfl
  rw [he]
  exact clipping hk (law h (edge_one (by omega)) (edge_less (by omega)))

theorem ceilings (hj : 0 < j) (hjk : j ≤ k) : ceilingCost k ≤ ceilingCost j := by
  have hk := hj.trans_le hjk
  have ha := scale_pos
  rw [ceilingCost, ceilingCost, level_formula, level_formula]
  push_cast
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ k by exact_mod_cast hjk) ha.le]

theorem compare (h : Five) (hj : 0<j) (hjk : j≤k) :
    close (signal k) (fun t => min (ceilingCost k) (signal j t)) := by
  apply (signal_formula h (hj.trans_le hjk)).trans
  have he := ((signal_formula h hj).cap (ceilingCost k)).symm
  simpa only [←min_assoc,min_eq_left (ceilings hj hjk)] using he

def nextValue (j k : ℕ) (z : ℝ) :=
  min (1/(k:ℝ)) (((j+1:ℕ):ℝ) * z / ((k+1:ℕ):ℝ))

theorem scale_back (k t : ℕ) :
    signal k t / (((k+1:ℕ):ℝ) * A) = Z (k+1) t := by
  have hp := scale_pos
  unfold Z signal
  field_simp

theorem next_eq (j k t : ℕ) :
    min (ceilingCost k) (signal j t) / (((k+1:ℕ):ℝ) * A) =
      nextValue j k (Z (j+1) t) := by
  have hp := scale_pos
  rw [← min_div_div_right (by positivity), nextValue, ceilingCost, level_formula]
  congr 1
  · field_simp
  unfold Z signal
  field_simp

theorem linkage (h : Five) (hj : 0<j) (hjk : j≤k) :
    close (Z (k+1)) (fun t => nextValue j k (Z (j+1) t)) := by
  have he := compare h hj hjk
  unfold close at he ⊢
  have hs := he.div_const (((k+1:ℕ):ℝ) * A)
  simpa only [sub_div,scale_back,next_eq,zero_div] using hs

theorem transfer (h : Five) (hj : 0<j) (hjk : j≤k)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hx : Tendsto (fun i => Z (j+1) (s i)) atTop (𝓝 x)) :
    Tendsto (fun i => Z (k+1) (s i)) atTop (𝓝 (nextValue j k x)) := by
  apply (linkage h hj hjk).transfer hs
  exact tendsto_const_nhds.min ((tendsto_const_nhds.mul hx).div_const _)

end Directions.BandGap.Lift.Drop.Joint
