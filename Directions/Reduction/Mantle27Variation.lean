module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# First variations under a density cap
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {lo hi u : Ω → ℝ} {B : ℝ}

/-- The first variation cannot improve under a mass-preserving transfer.
The removable and available densities are `lo` and `hi`. -/
def Stationary (μ : Measure Ω) (lo hi u : Ω → ℝ) : Prop :=
  ∀ d : Ω → ℝ, Measurable d → Integrable d μ →
    (∀ᵐ x ∂μ, -lo x ≤ d x ∧ d x ≤ hi x) →
    (∫ x, d x ∂μ) = 0 → (∫ x, u x * d x ∂μ) ≤ 0

/-- All removable mass has higher marginal value than all available space. -/
def Threshold (μ : Measure Ω) (lo hi u : Ω → ℝ) (c : ℝ) : Prop :=
  ∀ᵐ x ∂μ, (0 < lo x → c ≤ u x) ∧ (0 < hi x → u x ≤ c)

private theorem no_transfer (hs : Stationary μ lo hi u)
    (hu : Measurable u) (hB : ∀ᵐ x ∂μ, ‖u x‖ ≤ B)
    {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hia : Integrable a μ) (hib : Integrable b μ)
    (ha₀ : ∀ᵐ x ∂μ, 0 ≤ a x ∧ a x ≤ lo x)
    (hb₀ : ∀ᵐ x ∂μ, 0 ≤ b x ∧ b x ≤ hi x)
    {t : ℝ} (hat : ∀ x, 0 < a x → u x < t) (hbt : ∀ x, 0 < b x → t < u x) :
    a =ᵐ[μ] 0 ∨ b =ᵐ[μ] 0 := by
  have hna : 0 ≤ᵐ[μ] a := ha₀.mono fun _ hx => hx.1
  have hnb : 0 ≤ᵐ[μ] b := hb₀.mono fun _ hx => hx.1
  by_cases hz : a =ᵐ[μ] 0
  · exact Or.inl hz
  right
  by_contra hz'
  let A := ∫ x, a x ∂μ
  let C := ∫ x, b x ∂μ
  have hA : 0 < A := lt_of_le_of_ne (integral_nonneg_of_ae hna)
    (Ne.symm (mt (integral_eq_zero_iff_of_nonneg_ae hna hia).mp hz))
  have hC : 0 < C := lt_of_le_of_ne (integral_nonneg_of_ae hnb)
    (Ne.symm (mt (integral_eq_zero_iff_of_nonneg_ae hnb hib).mp hz'))
  let l := C / (A+C)
  let r := A / (A+C)
  have hden := add_pos hA hC
  have hl : 0 < l := div_pos hC hden
  have hr : 0 < r := div_pos hA hden
  have hl' : l ≤ 1 := (div_le_one hden).mpr (le_add_of_nonneg_left hA.le)
  have hr' : r ≤ 1 := (div_le_one hden).mpr (le_add_of_nonneg_right hC.le)
  let d := fun x => r * b x - l * a x
  have hid : Integrable d μ := (hib.const_mul r).sub (hia.const_mul l)
  have h0 : (∫ x, d x ∂μ) = 0 := by
    rw [show (∫ x, d x ∂μ) = _ from integral_sub (hib.const_mul r) (hia.const_mul l),
      integral_const_mul, integral_const_mul]
    change A/(A+C)*C - C/(A+C)*A = 0
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm C A, sub_self]
  have hbd : ∀ᵐ x ∂μ, -lo x ≤ d x ∧ d x ≤ hi x := by
    filter_upwards [ha₀,hb₀] with x ax bx
    have ha' := (mul_le_of_le_one_left ax.1 hl').trans ax.2
    have hb' := (mul_le_of_le_one_left bx.1 hr').trans bx.2
    exact ⟨by dsimp [d]; linarith only [ha',mul_nonneg hr.le bx.1],
      by dsimp [d]; linarith only [hb',mul_nonneg hl.le ax.1]⟩
  have hd := hs d ((hb.const_mul r).sub (ha.const_mul l)) hid hbd h0
  have hiu := hid.bdd_mul hu.aestronglyMeasurable hB
  let w := fun x => u x * d x - t * d x
  have hiw : Integrable w μ := hiu.sub (hid.const_mul t)
  have hnw : 0 ≤ᵐ[μ] w := by
    filter_upwards [ha₀,hb₀] with x ax bx
    have ha' : 0 ≤ (t-u x) * (l*a x) := by
      rcases ax.1.eq_or_lt with h|h
      · rw [← h, mul_zero, mul_zero]
      exact mul_nonneg (sub_nonneg.mpr (hat x h).le) (mul_nonneg hl.le h.le)
    have hb' : 0 ≤ (u x-t) * (r*b x) := by
      rcases bx.1.eq_or_lt with h|h
      · rw [← h, mul_zero, mul_zero]
      exact mul_nonneg (sub_nonneg.mpr (hbt x h).le) (mul_nonneg hr.le h.le)
    change 0 ≤ u x * (r*b x-l*a x) - t * (r*b x-l*a x)
    linarith only [ha',hb']
  have hzw : w =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae hnw hiw).mp
    refine le_antisymm ?_ (integral_nonneg_of_ae hnw)
    rw [show (∫ x, w x ∂μ) = _ from integral_sub hiu (hid.const_mul t),
      integral_const_mul, h0, mul_zero, sub_zero]
    exact hd
  apply hz
  filter_upwards [ha₀,hb₀,hzw] with x ax bx wx
  change a x = 0
  rcases ax.1.eq_or_lt with h|h
  · exact h.symm
  have hx := hat x h
  have hbz : b x = 0 := le_antisymm (le_of_not_gt fun ht => hx.asymm (hbt x ht)) bx.1
  have hp := mul_pos (sub_pos.mpr hx) (mul_pos hl h)
  change u x * (r*b x-l*a x) - t * (r*b x-l*a x) = 0 at wx
  rw [hbz] at wx
  linarith only [hp,wx]

theorem Stationary.separate (hs : Stationary μ lo hi u)
    (hu : Measurable u) (hB : ∀ᵐ x ∂μ, ‖u x‖ ≤ B)
    (hlo : Measurable lo) (hhi : Measurable hi)
    (ilo : Integrable lo μ) (ihi : Integrable hi μ)
    (nlo : 0 ≤ᵐ[μ] lo) (nhi : 0 ≤ᵐ[μ] hi) (t : ℝ) :
    (∀ᵐ x ∂μ, 0 < lo x → t ≤ u x) ∨ (∀ᵐ x ∂μ, 0 < hi x → u x ≤ t) := by
  let A := {x | u x < t}
  let C := {x | t < u x}
  have ha : MeasurableSet A := measurableSet_lt hu measurable_const
  have hc : MeasurableSet C := measurableSet_lt measurable_const hu
  have ha₀ : ∀ᵐ x ∂μ, 0 ≤ A.indicator lo x ∧ A.indicator lo x ≤ lo x := by
    filter_upwards [nlo] with x hx
    change 0 ≤ lo x at hx
    by_cases h : x ∈ A <;> simp [h,hx]
  have hc₀ : ∀ᵐ x ∂μ, 0 ≤ C.indicator hi x ∧ C.indicator hi x ≤ hi x := by
    filter_upwards [nhi] with x hx
    change 0 ≤ hi x at hx
    by_cases h : x ∈ C <;> simp [h,hx]
  have hat : ∀ x, 0 < A.indicator lo x → u x < t := by
    intro x hx
    by_contra h
    rw [indicator_of_notMem (show x ∉ A from h)] at hx
    exact lt_irrefl _ hx
  have hct : ∀ x, 0 < C.indicator hi x → t < u x := by
    intro x hx
    by_contra h
    rw [indicator_of_notMem (show x ∉ C from h)] at hx
    exact lt_irrefl _ hx
  rcases no_transfer hs hu hB (hlo.indicator ha) (hhi.indicator hc)
    (ilo.indicator ha) (ihi.indicator hc) ha₀ hc₀ hat hct with h|h
  · left
    filter_upwards [h] with x hx hp
    apply le_of_not_gt
    intro hlt
    exact hp.ne ((indicator_of_mem (show x ∈ A from hlt) lo).symm.trans hx).symm
  · right
    filter_upwards [h] with x hx hp
    apply le_of_not_gt
    intro hlt
    exact hp.ne ((indicator_of_mem (show x ∈ C from hlt) hi).symm.trans hx).symm

theorem Stationary.threshold (hs : Stationary μ lo hi u)
    (hu : Measurable u) (hB : ∀ᵐ x ∂μ, ‖u x‖ ≤ B)
    (hlo : Measurable lo) (hhi : Measurable hi)
    (ilo : Integrable lo μ) (ihi : Integrable hi μ)
    (nlo : 0 ≤ᵐ[μ] lo) (nhi : 0 ≤ᵐ[μ] hi) :
    ∃ c : ℝ, Threshold μ lo hi u c := by
  let S : ℚ → Prop := fun q => ∀ᵐ x ∂μ, 0 < lo x → (q:ℝ) ≤ u x
  let G : Set Ω := {x | ‖u x‖ ≤ B ∧ ∀ q : ℚ,
      (S q → 0 < lo x → (q:ℝ) ≤ u x) ∧ (¬ S q → 0 < hi x → u x ≤ q)}
  have hg : ∀ᵐ x ∂μ, x ∈ G := by
    refine hB.and (ae_all_iff.mpr ?_)
    intro q
    by_cases h : S q
    · filter_upwards [show ∀ᵐ x ∂μ, 0 < lo x → (q:ℝ) ≤ u x from h] with x hx
      exact ⟨fun _ => hx, fun hn => (hn h).elim⟩
    · have hh := (hs.separate hu hB hlo hhi ilo ihi nlo nhi q).resolve_left h
      filter_upwards [hh] with x hx
      exact ⟨fun hh' => (h hh').elim, fun _ => hx⟩
  let C := insert (-|B|) (u '' {x | x ∈ G ∧ 0 < hi x})
  have hn : C.Nonempty := ⟨_,mem_insert ..⟩
  have hb : BddAbove C := by
    refine ⟨|B|, ?_⟩
    rintro t (h|⟨x,⟨hx,_⟩,rfl⟩)
    · exact h.le.trans (neg_le_self (abs_nonneg _))
    have h := hx.1
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_abs_self _))
  refine ⟨sSup C, ?_⟩
  filter_upwards [hg] with x hx
  refine ⟨fun hp => csSup_le hn ?_, fun hp => le_csSup hb (Or.inr ⟨x,⟨hx,hp⟩,rfl⟩)⟩
  rintro t (h|⟨y,⟨hy,hy'⟩,rfl⟩)
  · have hh := hx.1
    rw [Real.norm_eq_abs] at hh
    exact h.le.trans (abs_le.mp (hh.trans (le_abs_self _))).1
  apply le_of_not_gt
  intro h
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  by_cases h : S q
  · exact hq.not_ge ((hx.2 q).1 h hp)
  · exact hq'.not_ge ((hy.2 q).2 h hy')

/-- If the unused part of every marginal level is null, the optimizer is a set.
The cap need not be constant. -/
theorem Threshold.saturated {c : ℝ} (ht : Threshold μ lo hi u c)
    (hlo : 0 ≤ᵐ[μ] lo) (hhi : 0 ≤ᵐ[μ] hi)
    (he : ∀ᵐ x ∂μ, u x = c → hi x = 0) :
    lo =ᵐ[μ] {x | c ≤ u x}.indicator (lo+hi) := by
  filter_upwards [ht,hlo,hhi,he] with x hx hl hh hx'
  by_cases h : c ≤ u x
  · rw [indicator_of_mem h, Pi.add_apply]
    have hz : hi x = 0 := by
      rcases hh.eq_or_lt with h0|h0
      · exact h0.symm
      exact hx' (le_antisymm (hx.2 h0) h)
    rw [hz,add_zero]
  rw [indicator_of_notMem h]
  exact le_antisymm (le_of_not_gt fun h0 => h (hx.1 h0)) hl

end Directions.Mantle
