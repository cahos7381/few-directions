module

public import Lift30.Ranks.ScoreMarks
public import Lift30.Flows.PathsProject

/-! # Reading velocities, activities, and lifted scores on the compact extension -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths
namespace Lift30.Second

variable {K : Type*} {M : ℝ}

abbrev forget (x : Layer K M) : World K := project Prod.fst x

abbrev rank (x : World K) := (flow K).rank x
abbrev swap (x : World K) := (flow K).Swap x

theorem z_shift (x : Layer K M) (j k t a : ℤ) :
    z (shift (j,k) x) t a = z x (j+t) (k+a) := rfl
theorem r_shift (x : Layer K M) (j k t a : ℤ) :
    r (shift (j,k) x) t a = r x (j+t) (k+a) := rfl
theorem s_shift (x : Layer K M) (j k t a : ℤ) :
    s (shift (j,k) x) t a = s x (j+t) (k+a) := rfl

theorem rank_shift (x : World K) (j k t i : ℤ) :
    rank (shift (j,k) x) t (rank x j i-k) = rank x (j+t) i-k := by
  rw [← root_eq]
  exact (flow K).rank_root x j k t i

theorem swap_shift (x : World K) (j k t i l : ℤ) :
    swap (shift (j,k) x) t (rank x j i-k) (rank x j l-k) ↔ swap x (j+t) i l := by
  rw [← root_eq]
  exact (flow K).swap_root x j k t i l

variable [TopologicalSpace K]

structure Readout (K : Type*) [TopologicalSpace K] where
  velocity : World K → ℤ → ℝ
  activity : World K → ℤ → ℝ
  vel_cont : ∀ i, Continuous (fun x => velocity x i)
  act_cont : ∀ t, Continuous (fun x => activity x t)

def Readout.vel (R : Readout K) (x : Layer K M) (i : ℤ) := R.velocity (forget x) i
def Readout.act (R : Readout K) (x : Layer K M) (t : ℤ) := R.activity (forget x) t

theorem continuous_forget : Continuous (forget (K:=K) (M:=M)) :=
  continuous_project continuous_fst

theorem Readout.continuous_vel (R : Readout K) (i : ℤ) :
    Continuous (fun x : Layer K M => R.vel x i) :=
  (R.vel_cont i).comp continuous_forget

theorem Readout.continuous_act (R : Readout K) (t : ℤ) :
    Continuous (fun x : Layer K M => R.act x t) :=
  (R.act_cont t).comp continuous_forget

structure Base (R : Readout K) (w : World K) : Prop where
  speeds : Function.Injective (R.velocity w)
  bounded : ∀ i, |R.velocity w i| ≤ 1
  binary : ∀ j, R.activity w j = 0 ∨ R.activity w j = 1
  live : ∀ j, R.activity w j = 1 ↔ ∃ i l, swap w j i l
  spatial : ∀ j k i, R.velocity (shift (j,k) w) (rank w j i-k) = R.velocity w i
  temporal : ∀ j k t, R.activity (shift (j,k) w) t = R.activity w (j+t)
  centered : Tendsto (fun m => blockMean m (fun i => R.velocity w i) 0) atTop (𝓝 0)

/-- Closed constraints inherited from the additional marked samples. -/
structure Equations (R : Readout K) (x : Layer K M) : Prop where
  transport : ∀ j i, z x j (rank x j i) = lifted x i
  constant_r : ∀ j i, r x j i = r x j 0
  constant_s : ∀ j i, s x j i = s x j 0
  nonneg : ∀ j, 0 ≤ r x j 0
  mass : ∀ j, r x j 0 + |s x j 0| = R.act x j
  edge : ∀ j i l, swap x j i l →
    r x j 0*(lifted x i-lifted x l) = s x j 0*(R.vel x i-R.vel x l)

def Affine (R : Readout K) (x : Layer K M) :=
  ∃ a b : ℝ, ∀ i, lifted x i = a*R.vel x i+b

def Readout.score (R : Readout K) (B : ℝ) (x : Layer K M) (i : ℕ) : ℝ :=
  signal B (R.vel x i) (lifted x i) (r x 0 0) (s x 0 0)

theorem Readout.continuous_score (R : Readout K) (B : ℝ) (i : ℕ) :
    Continuous (fun x : Layer K M => R.score B x i) := by
  have hv := R.continuous_vel (M:=M) i
  have hz := continuous_lifted (K:=K) (M:=M) i
  have hr := continuous_r (K:=K) (M:=M) 0 0
  have hs := continuous_s (K:=K) (M:=M) 0 0
  exact (hv.mul ((hr.mul hz).sub (hs.mul hv))).div
    (hr.max continuous_const) (fun x => (lt_of_lt_of_le (weight_pos B) (le_max_right _ _)).ne')

variable {R : Readout K} {x : Layer K M} {j i l : ℤ}

theorem Equations.clock_shift (he : Equations R x) (j k t : ℤ) :
    clock (shift (j,k) x) t = clock x (j+t) := by
  rw [clock,s_shift,r_shift,he.constant_s (j+t) (k+0),he.constant_r (j+t) (k+0)]
  rfl

theorem Equations.lifted_shift (he : Equations R x) (j k i : ℤ) :
    lifted (shift (j,k) x) (rank x j i-k) = lifted x i := by
  rw [lifted,z_shift,add_zero,add_sub_cancel]
  exact he.transport j i

theorem Equations.r_live (he : Equations R x) (hb : Base R (forget x))
    (hj : R.act x j = 1) : r x j 0 ≠ 0 := by
  obtain ⟨i,l,h⟩ := (hb.live j).mp hj
  have hm := he.mass j
  have heq := he.edge j i l h
  have hne : R.vel x i - R.vel x l ≠ 0 :=
    sub_ne_zero.mpr (hb.speeds.ne ((flow K).swap_ne h))
  intro hr
  rw [hr,zero_mul,eq_comm] at heq
  have hs := (mul_eq_zero.mp heq).resolve_right hne
  rw [hr,hs,abs_zero,zero_add,hj] at hm
  exact zero_ne_one hm

theorem Equations.crossing (he : Equations R x) (hb : Base R (forget x))
    (h : swap x j i l) :
    lifted x i-lifted x l = clock x j*(R.vel x i-R.vel x l) := by
  have hr := he.r_live hb ((hb.live j).mpr ⟨i,l,h⟩)
  rw [clock,div_mul_eq_mul_div,eq_div_iff hr,mul_comm _ (r x j 0)]
  exact he.edge j i l h

theorem Equations.calibrated (he : Equations R x) (hb : Base R (forget x))
    (ha : Affine R x) (B : ℝ) : CalibratedRow (R.score B x) := by
  refine ⟨R.vel x,lifted x,r x 0 0/max (r x 0 0) (weight B),clock x 0,
    ?_,?_,ha,hb.centered⟩
  · intro i
    by_cases h : r x 0 0 = 0
    · have hd : R.act x 0 = 0 := (hb.binary 0).resolve_right (fun hj => he.r_live hb hj h)
      have hm := he.mass 0
      rw [h,zero_add,hd,abs_eq_zero] at hm
      simp only [Readout.score,h,hm,signal_zero,zero_div,zero_mul]
    · exact signal_factored _ _ _ _ _ h
  · rcases hb.binary 0 with h|h
    · left
      have hm := he.mass 0
      rw [show R.act x 0 = 0 from h] at hm
      have hr : r x 0 0 = 0 := by linarith [abs_nonneg (s x 0 0),he.nonneg 0]
      rw [hr,zero_div]
    · right
      obtain ⟨i,l,hs⟩ := (hb.live 0).mp h
      exact ⟨i,l,hb.speeds.ne ((flow K).swap_ne hs),he.crossing hb hs⟩

end Lift30.Second
