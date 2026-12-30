module

public import Lift30.Local.LocalPeriods

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Sliding boxes for subprobability kernels

Take the mass of one compact box and all its translates. On bounded
horizontal strips the resulting function tends to zero at vertical
infinity. Translation identities holding almost everywhere for fibres
give exact translation identities for every center of this box.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

def window (r x : ℝ) := Icc (x-r) (x+r)

theorem window_measurable (r x : ℝ) : MeasurableSet (window r x) := measurableSet_Icc

def logTail (n : ℕ) := {y : ℝ | (n:ℝ) ≤ |y|}

theorem logTail_measurable (n : ℕ) : MeasurableSet (logTail n) :=
  measurableSet_le measurable_const continuous_abs.measurable

theorem logTail_antitone : Antitone logTail := by
  intro i j hij y hy
  exact le_trans (Nat.cast_le (α := ℝ) |>.mpr hij) (show (j:ℝ) ≤ |y| from hy)

theorem logTail_empty : (⋂ n, logTail n) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨n,hn⟩ := exists_nat_gt |y|
  exact (not_le.mpr hn) (mem_iInter.mp hy n)

structure SubLaw (L : ℝ → Measure ℝ) : Prop where
  eval : ∀ s, MeasurableSet s → Measurable (fun x => L x s)
  mass : ∀ t, L t univ ≤ 1

def BoxMass (L : ℝ → Measure ℝ) (r x y : ℝ) : ENNReal :=
  ∫⁻ t in window r x, L t (window r y)

def LawTranslate (L M : ℝ → Measure ℝ) (a b : ℝ) : Prop :=
  ∀ᵐ t : ℝ, ∀ r y : ℝ, L (t-a) (window r (y-b)) = M t (window r y)

variable {L M : ℝ → Measure ℝ} {a b r : ℝ}

theorem SubLaw.le_one (h : SubLaw L) (t : ℝ) (s : Set ℝ) : L t s ≤ 1 :=
  (measure_mono (subset_univ _)).trans (h.mass t)

theorem SubLaw.tail (h : SubLaw L) (t : ℝ) :
    Tendsto (fun n => L t (logTail n)) atTop (𝓝 0) := by
  have hh := tendsto_measure_iInter_atTop (μ := L t)
    (fun n => (logTail_measurable n).nullMeasurableSet) logTail_antitone
    ⟨0,ne_top_of_le_ne_top ENNReal.one_ne_top (h.le_one _ _)⟩
  rwa [logTail_empty,measure_empty] at hh

theorem SubLaw.integral_tail (h : SubLaw L) (R : ℝ) :
    Tendsto (fun n => ∫⁻ t in window R 0, L t (logTail n)) atTop (𝓝 0) := by
  have hh := tendsto_lintegral_of_dominated_convergence
    (μ := volume.restrict (window R 0)) (F := fun n t => L t (logTail n))
    (f := fun _ => 0) (fun _ => 1) (fun n => h.eval _ (logTail_measurable n))
    (fun n => ae_of_all _ (fun t => h.le_one t _))
    (by rw [setLIntegral_const,one_mul]; exact measure_Icc_lt_top.ne)
    (ae_of_all _ (fun t => h.tail t))
  rwa [lintegral_zero] at hh

theorem window_subset_origin {R x : ℝ} (hx : |x| ≤ R) :
    window r x ⊆ window (R+r) 0 := by
  intro z hz
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  obtain ⟨hz₁,hz₂⟩ := hz
  exact ⟨by linarith,by linarith⟩

theorem window_subset_tail {n : ℕ} {y : ℝ} (hy : n+r < |y|) :
    window r y ⊆ logTail n := by
  intro z hz
  obtain ⟨hz₁,hz₂⟩ := hz
  have hh := (abs_sub_le_iff.mpr ⟨show y-z ≤ r by linarith,show z-y ≤ r by linarith⟩)
  have h₁ := abs_sub_le y z 0
  rw [sub_zero,sub_zero] at h₁
  change (n:ℝ) ≤ |z|
  linarith

theorem SubLaw.strip (h : SubLaw L) (hp : 0 < BoxMass L r 0 0) :
    StripBound (BoxMass L r) := by
  intro R _
  obtain ⟨n,hn⟩ := ((h.integral_tail (R+r)).eventually_lt_const hp).exists
  refine ⟨n+r,fun x y hx he => ?_⟩
  by_contra! hy
  have hh : BoxMass L r x y ≤ ∫⁻ t in window (R+r) 0, L t (logTail n) :=
    lintegral_mono' (Measure.restrict_mono (window_subset_origin hx) le_rfl)
      (fun t => measure_mono (window_subset_tail hy))
  exact (not_lt.mpr (he ▸ hh : BoxMass L r 0 0 ≤ _)) hn

theorem SubLaw.positive_box (h : SubLaw L) (hn : ¬∀ᵐ t : ℝ, L t univ = 0) :
    ∃ r : ℝ, 0 < BoxMass L r 0 0 := by
  by_contra! he
  have hz (n : ℕ) : ∀ᵐ t : ℝ, t ∈ window n 0 → L t (window n 0) = 0 := by
    apply (ae_restrict_iff' (window_measurable _ _)).mp
    exact (lintegral_eq_zero_iff (h.eval _ (window_measurable _ _))).mp
      (nonpos_iff_eq_zero.mp (he n))
  apply hn
  filter_upwards [ae_all_iff.mpr hz] with t ht
  apply measure_mono_null _ (measure_iUnion_null (s := fun n : ℕ => window (n+|t|) 0) ?_)
  · intro y _
    obtain ⟨n,hn⟩ := exists_nat_gt |y|
    have hh := abs_nonneg t
    exact mem_iUnion.mpr ⟨n,by
      obtain ⟨h₁,h₂⟩ := abs_le.mp hn.le
      exact ⟨by linarith,by linarith⟩⟩
  intro n
  obtain ⟨m,hm⟩ := exists_nat_gt (n+|t|)
  have ht' : |t| ≤ m := by linarith [Nat.cast_nonneg (α := ℝ) n]
  apply measure_mono_null _ (ht m ?_)
  · intro y hy
    obtain ⟨h₁,h₂⟩ := hy
    exact ⟨by linarith,by linarith⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht'
  exact ⟨by linarith,by linarith⟩

theorem LawTranslate.box (ht : LawTranslate L M a b) (h : SubLaw L) (r : ℝ) :
    Translate (BoxMass L r) (BoxMass M r) a b := by
  intro x y
  have he : (fun t : ℝ => t-a) ⁻¹' window r (x-a) = window r x := by
    ext t
    simp only [window,mem_preimage,mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hm := (measurePreserving_sub_right volume a).restrict_preimage
    (window_measurable r (x-a))
  rw [he] at hm
  unfold BoxMass
  rw [← hm.lintegral_comp (h.eval _ (window_measurable r (y-b)))]
  exact lintegral_congr_ae (ae_restrict_of_ae (ht.mono fun t h' => h' r y))

theorem SubLaw.power (h : SubLaw L) (hn : ¬∀ᵐ t : ℝ, L t univ = 0) (M : ℝ → Measure ℝ) :
    ∃ c p : ℝ, 0 < c ∧ ∀ u z : ℝ, 0 < u → 0 < z →
      LawTranslate L M (Real.log u) (Real.log z) → z = c*u^p := by
  obtain ⟨r,hr⟩ := h.positive_box hn
  obtain ⟨c,p,hc,hp⟩ := (h.strip hr).power (BoxMass M r)
  exact ⟨c,p,hc,fun u z hu hz ht => hp u z hu hz (ht.box h r)⟩

end Directions.BandGap.Lift
