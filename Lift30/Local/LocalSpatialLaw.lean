module

public import Lift30.Local.LocalPairAligned

/-! # Diffuse spatial laws for random charts

The translated original chart has a stationary distribution in the limit.
The identity between the two charts transfers the limiting empirical law
back to the initial, possibly unnormalized, chart. -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift
open Rank Average

attribute [local instance] pointMetric pointMeasurable pointBorel

namespace Spatial

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedField E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E] {F : Flow Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V : Ω → ℤ → E}

omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem affine_injective {u v : ℤ → E} {a b : E} (ha : a ≠ 0)
    (h : ∀ i, v i = a*u i+b) (hi : Function.Injective u) : Function.Injective v := by
  intro i j hij
  rw [h,h] at hij
  exact hi (mul_left_cancel₀ ha (add_right_cancel hij))

omit [ProperSpace E] in
theorem DiffuseLimit.affine_back {u v : ℤ → E} (hv : DiffuseLimit v)
    {a b : E} (ha : a ≠ 0) (h : ∀ i, v i = a*u i+b) : DiffuseLimit u := by
  let f := fun x : E => a⁻¹*(x-b)
  have hf : Continuous f := continuous_const.mul (continuous_id.sub continuous_const)
  have hi : Function.Injective f := fun _ _ he => sub_left_inj.mp
    (mul_left_cancel₀ (inv_ne_zero ha) he)
  have hu : f ∘ v = u := by
    funext i
    rw [Function.comp_apply,h]
    exact (show a⁻¹*(a*u i+b-b)=u i by rw [add_sub_cancel_right,inv_mul_cancel_left₀ ha])
  rw [← hu]
  exact hv.map hf hi

theorem ae_injective_map {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {Y : Type*} [MeasurableSpace Y] {U : X → Y} (hu : Measurable U)
    {g : Y → ℤ → E} (hg : ∀ i, Measurable (fun y => g y i))
    (hinj : ∀ᵐ x ∂ν, Function.Injective (g (U x))) :
    ∀ᵐ y ∂ν.map U, Function.Injective (g y) := by
  have h (i j : ℤ) : ∀ᵐ y ∂ν.map U, g y i = g y j → i = j := by
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ => he
    have hm : ∀ᵐ y ∂ν.map U, g y i ≠ g y j :=
      (ae_map_iff hu.aemeasurable (measurableSet_eq_fun (hg i) (hg j)).compl).mpr
        (hinj.mono fun _ hi => hi.ne he)
    exact hm.mono fun _ hx hy => (hx hy).elim
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with y hy
  exact fun {i j} => hy i j

theorem translated_diffuse {ν : ProbabilityMeasure (ℤ → OnePoint E)}
    (hs : ν.map (shiftCode 1) = ν)
    (hi : ∀ᵐ y ∂(ν : Measure (ℤ → OnePoint E)), Function.Injective (fun i => unpoint (y i))) :
    ∀ᵐ y ∂(ν : Measure (ℤ → OnePoint E)), DiffuseLimit (fun i => unpoint (y i)) := by
  let U := shiftAxis (OnePoint E)
  let f := fun y : ℤ → OnePoint E => unpoint (y 0)
  have hu : U.Preserves (ν : Measure (ℤ → OnePoint E)) :=
    axis_preserves ⟨(continuous_shiftCode 1).measurable,congrArg Subtype.val hs⟩
      (continuous_shiftCode (-1)).measurable
  have hf : Measurable f := measurable_unpoint.comp (measurable_pi_apply 0)
  obtain ⟨η,hη⟩ := spatial_law hu hf
  have he (y : ℤ → OnePoint E) (i : ℤ) : f (U.move i y) = unpoint (y i) := by
    simp [f,U,shiftAxis,shiftCode]
  have hd : ∀ᵐ y ∂(ν : Measure (ℤ → OnePoint E)),
      Function.Injective (fun i : ℕ => id (f (U.pos^[i] y))) := by
    filter_upwards [hi] with y hy
    intro i j hij
    simp only [id,← U.nat_move,he] at hij
    exact Nat.cast_injective (R:=ℤ) (hy hij)
  filter_upwards [hη.convergence,hη.diffuse hu hf continuous_id hd] with y hy hh
  exact ⟨η y,hy.centered (fun i => (he y i).symm),hh⟩

theorem chart_diffuse (hV : LocalHorizontal F μ V) (hs : F.Stationary μ)
    (hnorm : ∀ᵐ ω ∂μ, V ω 0=0 ∧ V ω 1=1)
    (htail : ∀ᵐ ω ∂μ, AxisTail (fun i => ‖V ω i‖)) :
    ∀ᵐ ω ∂μ, DiffuseLimit (V ω) := by
  obtain ⟨s,π,hφ,hπ,hσ,ht⟩ := pair_subsequence hV hs
  have hm := Measurable.of_eval hV.measurable
  have hv : ∀ᵐ p ∂(π : Measure (Joint E)), Function.Injective p.1 := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    change ∀ᵐ v ∂(π.map Prod.fst : Measure (ℤ → E)), Function.Injective v
    rw [hπ]
    exact ae_injective_map hm (g:=id) (fun i => measurable_pi_apply i) hV.injective
  have ha := pair_aligned hV hs hnorm htail hφ ht
  have hw : ∀ᵐ y ∂(π.map Prod.snd : Measure (ℤ → OnePoint E)),
      Function.Injective (fun i => unpoint (y i)) := by
    refine ae_injective_map (ν:=(π : Measure (Joint E))) measurable_snd
      (g:=fun y i => unpoint (y i)) (fun i => measurable_unpoint.comp (measurable_pi_apply i)) ?_
    filter_upwards [hv,ha] with p hp he
    obtain ⟨a,b,hn,hh⟩ := he
    exact affine_injective hn hh hp
  have hd := translated_diffuse hσ hw
  rw [ProbabilityMeasure.toMeasure_map] at hd
  apply ae_of_ae_map hm.aemeasurable
  rw [← hπ]
  apply ae_first
  filter_upwards [ha,ae_of_ae_map measurable_snd.aemeasurable hd] with p he hp
  obtain ⟨a,b,hn,hh⟩ := he
  exact hp.affine_back hn hh

end Spatial

open Spatial

namespace LocalHorizontal

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedField E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E] {F : Flow Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V : Ω → ℤ → E}

theorem law_normalized (hV : LocalHorizontal F μ V) (hs : F.Stationary μ)
    (hnorm : ∀ᵐ ω ∂μ, V ω 0=0 ∧ V ω 1=1)
    (htail : ∀ᵐ ω ∂μ, AxisTail (fun i => ‖V ω i‖)) : LocalHorizontalLaw μ V :=
  horizontal_law hV.measurable (chart_diffuse hV hs hnorm htail)

theorem law (hV : LocalHorizontal F μ V) (hs : F.Stationary μ)
    (htail : ∀ᵐ ω ∂μ, AxisTail (fun i => ‖V ω i‖)) : LocalHorizontalLaw μ V := by
  let d := fun ω => (V ω 1-V ω 0)⁻¹
  let W := fun ω i => d ω * (V ω i-V ω 0)
  have hd : ∀ᵐ ω ∂μ, d ω ≠ 0 :=
    hV.injective.mono fun _ hi => inv_ne_zero (sub_ne_zero.mpr (hi.ne one_ne_zero))
  have he (ω : Ω) (i : ℤ) : W ω i = d ω * V ω i + -(d ω * V ω 0) := by
    dsimp [W]
    rw [mul_sub,sub_eq_add_neg]
  have hW : LocalHorizontal F μ W := by
    constructor
    · intro i
      exact ((hV.measurable 1).sub (hV.measurable 0)).inv.mul
        ((hV.measurable i).sub (hV.measurable 0))
    · filter_upwards [hV.injective,hd] with ω hi hω
      exact affine_injective hω (he ω) hi
    intro t k
    filter_upwards [hV.shift t k,hd,(hs.root t k).quasiMeasurePreserving.ae hd] with ω h h₀ h₁
    obtain ⟨a,b,ha,hx⟩ := h
    let x := F.root ω t k
    refine ⟨d x*a*(d ω)⁻¹,d x*(a*V ω 0+b-V x 0),
      mul_ne_zero (mul_ne_zero h₁ ha) (inv_ne_zero h₀),?_⟩
    intro i
    change d x*(V x (F.relabel ω t k i)-V x 0) =
      d x*a*(d ω)⁻¹*(d ω*(V ω i-V ω 0))+d x*(a*V ω 0+b-V x 0)
    rw [mul_assoc (d x*a),inv_mul_cancel_left₀ h₀,show V x _ = _ from hx i]
    ring
  have hn : ∀ᵐ ω ∂μ, W ω 0 = 0 ∧ W ω 1 = 1 := by
    filter_upwards [hV.injective] with ω hi
    exact ⟨by simp [W],inv_mul_cancel₀ (sub_ne_zero.mpr (hi.ne one_ne_zero))⟩
  have ht : ∀ᵐ ω ∂μ, AxisTail (fun i => ‖W ω i‖) := by
    filter_upwards [htail] with ω hω
    exact hω.affine (Equiv.refl ℤ) (C:=0) (by simp) (he ω)
  apply horizontal_law hV.measurable
  filter_upwards [chart_diffuse hW hs hn ht,hd] with ω hw hω
  exact hw.affine_back hω (he ω)

end LocalHorizontal
end Directions.BandGap.Lift
