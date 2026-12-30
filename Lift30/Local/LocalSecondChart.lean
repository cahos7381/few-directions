module

public import Lift30.Local.LocalChartData
public import Lift30.Local.LocalPaired
public import Lift30.Local.LocalSteps

/-! # A finite pole gives a second horizontal coordinate

After centering the clock at the pole, its change of frame is purely
multiplicative. This preserves the vertical differences up to scale. -/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift
open Rank Average

theorem proportional_axes {Ω E : Type*} [MeasurableSpace Ω] [Field E]
    {μ : Measure Ω} {U : Axis Ω} (hu : U.Preserves μ) {Z : Ω → ℤ → E}
    (h : ∀ᵐ ω ∂μ, ∃ a : E, a ≠ 0 ∧ ∀ j, Z ω (1+j) = a * Z (U.pos ω) j) (t : ℤ) :
    ∀ᵐ ω ∂μ, ∃ a : E, a ≠ 0 ∧ ∀ j, Z ω (t+j) = a * Z (U.move t ω) j := by
  let P := fun ω i => ∃ a : E, a ≠ 0 ∧ ∀ j, Z ω (i+j) = a * Z (U.move i ω) j
  have h₀ : ∀ᵐ ω ∂μ, P ω 0 := Eventually.of_forall fun ω =>
    ⟨1,one_ne_zero,fun j => by rw [zero_add,U.zero,one_mul]⟩
  have he (k : ℤ) : ∀ᵐ ω ∂μ, P (U.pos ω) k ↔ P ω (k+1) := by
    filter_upwards [h] with ω hω
    obtain ⟨a,ha,hs⟩ := hω
    constructor
    · rintro ⟨b,hb,hw⟩
      refine ⟨a*b,mul_ne_zero ha hb,?_⟩
      intro j
      rw [show k+1+j = 1+(k+j) by omega,hs,hw,mul_assoc,U.add k 1]
    rintro ⟨b,hb,hw⟩
    refine ⟨a⁻¹*b,mul_ne_zero (inv_ne_zero ha) hb,?_⟩
    intro j
    apply mul_left_cancel₀ ha
    rw [← hs,show 1+(k+j)=k+1+j by omega,hw,← mul_assoc,mul_inv_cancel_left₀ ha,U.add k 1]
  exact (axis_ae_propagate hu h₀ he).mono fun _ hω => hω t

namespace LocalChartData

variable {Ω K E : Type} [MeasurableSpace Ω] [Field K] [NormedField E]
    [MeasurableSpace E] [ProperSpace E] [BorelSpace E]
    {μ : Measure Ω} {F : Flow Ω} {P : Ω → Profile}
    {Q D : Ω → ℤ → K × K} {φ : K →+* E} {V Y S : Ω → ℤ → E}

theorem vertical (hd : LocalChartData F μ P Q D φ V Y S) (hp : LocalRowLaw F μ P)
    (hv : StableHorizontal F μ V) : StationarySize μ (fun ω => stepSize (Y ω)) := by
  refine ⟨fun i => (hd.measurableY (i+1)).dist (hd.measurableY i),?_⟩
  intro k
  obtain ⟨X,R,hr⟩ := hp.represents
  refine ⟨F.space.move k,hp.stationary.space k,?_⟩
  filter_upwards [hv.shift 0 k,hr.shifts 0 k,hd.spatial k,hd.link,
      (hp.stationary.space k).quasiMeasurePreserving.ae hd.link] with ω hw hm hs hl hl'
  have he : (P ω).grid.hit (k+1) k = 0 +
      (P (F.root ω 0 k)).grid.hit (F.relabel ω 0 k (k+1)) (F.relabel ω 0 k k) :=
    hm.hit (show k+1 ≠ k by omega)
  simp only [Flow.root,F.time.zero,F.relabel_apply,F.initial,add_sub_cancel_left,sub_self,
    zero_add] at he hw
  have ha := hw (k+1)
  have hb := hw k
  rw [add_sub_cancel_left] at ha
  rw [sub_self] at hb
  rw [stepSize,stepSize,zero_add,dist_eq_norm,dist_eq_norm,
    hl' 1 0 one_ne_zero,hl (k+1) k (by omega),ha,hb,hs,he]

theorem second (hd : LocalChartData F μ P Q D φ V Y S) (hp : LocalRowLaw F μ P)
    (hv : StableHorizontal F μ V) {c : Ω → E} (hc : Measurable c)
    (hs : ∀ k, ∀ᵐ ω ∂μ, c (F.space.move k ω) = c ω)
    (ht : ∀ᵐ ω ∂μ, ∃ a : E, a ≠ 0 ∧ c ω-S ω 1=a*c (F.time.pos ω) ∧
      ∀ j, S ω (1+j)-S ω 1=a*S (F.time.pos ω) j)
    (hn : ∀ᵐ ω ∂μ, ∀ j, c ω ≠ S ω j) :
    LocalHorizontal F μ (fun ω i => Y ω i-c ω*V ω i) := by
  let Z := fun ω j => S ω j-c ω
  let W := fun ω i => Y ω i-c ω*V ω i
  have hlink : ∀ᵐ ω ∂μ, ∀ i l, i ≠ l →
      W ω i-W ω l = (V ω i-V ω l)*Z ω ((P ω).grid.hit i l) := by
    filter_upwards [hd.link] with ω hl i l h
    dsimp [W,Z]
    linear_combination hl i l h
  have hz : ∀ᵐ ω ∂μ, ∃ a : E, a ≠ 0 ∧ ∀ j, Z ω (1+j) = a*Z (F.time.pos ω) j := by
    filter_upwards [ht] with ω hω
    obtain ⟨a,ha,hc',he⟩ := hω
    refine ⟨a,ha,?_⟩
    intro j
    dsimp [Z]
    linear_combination he j - hc'
  refine ⟨fun i => (hd.measurableY i).sub (hc.mul (hv.measurable i)),?_,?_⟩
  · filter_upwards [hv.injective,hlink,hn] with ω hi hl hω
    change Function.Injective (W ω)
    intro i l hil
    by_contra h
    have hh := hl i l h
    rw [hil,sub_self] at hh
    exact (mul_ne_zero (sub_ne_zero.mpr (hi.ne h)) (sub_ne_zero.mpr (hω _).symm)) hh.symm
  intro t k
  obtain ⟨X,R,hr⟩ := hp.represents
  filter_upwards [hv.shift t k,hr.shifts t k,hlink,
    (hp.stationary.root t k).quasiMeasurePreserving.ae hlink,
    (hp.stationary.time t).quasiMeasurePreserving.ae (hd.spatial k),
    (hp.stationary.time t).quasiMeasurePreserving.ae (hs k),
    proportional_axes hp.stationary.time hz t] with ω hw hm hl hl' hs' hc' he
  obtain ⟨a,ha,he⟩ := he
  let x := F.root ω t k
  let e := F.relabel ω t k
  have hZ (j : ℤ) : Z ω (t+j) = a*Z x j := by
    rw [he]
    simp only [Z,x,Flow.root,hs',hc']
  have hdif (i : ℤ) : W ω i-W ω 0 = a*(W x (e i)-W x (e 0)) := by
    by_cases h : i = 0
    · rw [h,sub_self,sub_self,mul_zero]
    have hh : (P ω).grid.hit i 0 = t + (P x).grid.hit (e i) (e 0) := hm.hit h
    rw [hl i 0 h,hh,hZ,hl' (e i) (e 0) (e.injective.ne h),hw,hw]
    ring
  refine ⟨a⁻¹,W x (e 0)-a⁻¹*W ω 0,inv_ne_zero ha,?_⟩
  intro i
  change W x (e i) = a⁻¹*W ω i+(W x (e 0)-a⁻¹*W ω 0)
  have hu := congrArg (a⁻¹ * ·) (hdif i)
  rw [inv_mul_cancel_left₀ ha] at hu
  linear_combination -hu

end LocalChartData
end Directions.BandGap.Lift
