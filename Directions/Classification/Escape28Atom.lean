module

public import Directions.Reduction.BandGapCloudExtract
public import Directions.Margin.OpenAngle28Compact

/-!
# The finite-site obstruction at every strict ratio below two

A non-collinear finite subset of the support of an empirical limit has mass at
most half the asymptotic direction ratio.  This step is independent of the
normalization, radius estimate and local unpredictability.
-/

@[expose] public section
noncomputable section
open Finset Complex MeasureTheory Filter
open scoped Classical ComplexConjugate Topology ENNReal

namespace Directions.BandGap.Escape28

open Wiring Wiring.Sectors OpenAngle28

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B c : ℝ}

theorem parcels (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    {V : Finset ℂ} (hv : ∀ p ∈ V, p ∈ live μ) {r η : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (he : η < 1) :
    ∀ᶠ i in atTop, ∀ p ∈ V, η * μ.real {p} * (P i).card < (parcel (P i) r p).card := by
  refine (eventually_all_finset V).mpr fun p h => ?_
  have hi := cone_integral ((hv p h) r hr) hr'
  have hc : η * μ.real {p} * r < ∫ z, cone p r z ∂μ := by
    rcases (show 0 ≤ μ.real {p} by positivity).eq_or_lt with h₀ | h₀
    · rw [← h₀,mul_zero,zero_mul]
      exact hi
    have hu := mul_lt_mul_of_pos_right he (mul_pos h₀ hr)
    linarith [cone_lower μ p hr hr']
  filter_upwards [(real_empirical_limit hl _ (cone_cont p r)).eventually_const_lt hc] with i hi
  have hn : (0:ℝ) < (P i).card := by exact_mod_cast card_pos.mpr (hp i)
  rw [lt_div_iff₀ hn] at hi
  apply lt_of_mul_lt_mul_right _ hr.le
  linarith [cone_upper (P i) p hr]

theorem finite_support_mass (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hg : ∀ i, General (P i)) (hs : Tendsto (fun i => (P i).card) atTop atTop)
    (hm : Upper P c) {V : Finset ℂ} (hv : ∀ p ∈ V, p ∈ live μ)
    (hn : ¬ Collinear ℝ (↑V : Set ℂ)) : 2 * μ.real V ≤ c := by
  by_contra! h
  have hη₀ : ∀ᶠ η in 𝓝 (1:ℝ), c < 2 * η * μ.real V :=
    (show Continuous (fun η : ℝ => 2 * η * μ.real V) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using h))
  obtain ⟨η,hη,he⟩ := ((hη₀.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Iio (1:ℝ)))).exists
  have he' : η < 1 := he
  obtain ⟨ε,hε,hε'⟩ := exists_between (sub_pos.mpr hη)
  obtain ⟨r,δ,hr,hr',hd,hsep,hs',hf⟩ := common_scale V
  have htail := (tendsto_const_div_atTop_nhds_zero_nat ((lines V).card : ℝ)).comp hs
  obtain ⟨i,hi,hb,ht⟩ := ((parcel_eventually hl hp hv hr hr').and
    ((parcels hl hp hv hr hr' he').and ((hm ε hε).and
      (htail.eventually_lt_const (show 0 < 2*η*μ.real V-c-ε by linarith))))).exists
  have hpos : (0:ℝ) < (P i).card := by exact_mod_cast card_pos.mpr (hp i)
  have hsmall : ((lines V).card:ℝ) < (2*η*μ.real V-c-ε) * (P i).card :=
    (div_lt_iff₀ hpos).mp ht.2
  have hw : 2 * (↑(∑ p ∈ V, (parcel (P i) r p).card) : ℝ) ≤
      ((lines (P i)).card:ℝ) + (lines V).card := by
    exact_mod_cast parcel_weighted (hg i) hn hr hd hsep hs' hf (fun _ h => (hi _ h).1)
  have hlow : η * μ.real V * (P i).card ≤ (↑(∑ p ∈ V, (parcel (P i) r p).card) : ℝ) := by
    rw [parcel_mass, mul_sum, sum_mul, Nat.cast_sum]
    exact sum_le_sum (fun p h => (hb p h).le)
  linarith [ht.1]

theorem not_atomic (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i)) (hg : ∀ i, General (P i))
    (hs : Tendsto (fun i => (P i).card) atTop atTop)
    (hm : Upper P c) (hc : c < 2) : ¬ (∀ᵐ z ∂μ, z ∈ atoms μ) := by
  intro ha
  obtain ⟨W,hW,hnW⟩ := noncollinear_atoms hl hp hn ha
  obtain ⟨Z,hZ,hM⟩ := finite_atom_mass ha (show c/2 < 1 by linarith)
  have hv : ∀ z ∈ W ∪ Z, z ∈ live μ := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact atom_live (hW h)
    exact atom_live (hZ h)
  have hcol : ¬ Collinear ℝ (↑(W ∪ Z) : Set ℂ) :=
    fun h => hnW (h.subset (show (↑W : Set ℂ) ⊆ ↑(W ∪ Z) from subset_union_left))
  have hlower := hM.trans_le
    (measureReal_mono (show (↑Z : Set ℂ) ⊆ ↑(W ∪ Z) from subset_union_right))
  linarith [finite_support_mass hl hp hg hs hm hv hcol]

theorem diffuse (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i)) (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hg : ∀ i, Regular (P i)) (hs : Tendsto (fun i => (P i).card) atTop atTop)
    (hf : ∀ i, ¬ Chief (P i) 2)
    (hm : Upper P c) (hc : c < 2) :
    NullSingletonClass μ ∧ NoReconstruction μ ∧ ∀ p d, μ (rayLine p d) = 0 := by
  have hm' : ∀ᶠ i in atTop, (lines (P i)).card ≤ 2*(P i).card := by
    filter_upwards [hm (2-c) (by linarith)] with i hi
    rw [show c+(2-c)=2 by ring] at hi
    exact_mod_cast hi
  have ho := localized hl hp hn hdiam hg hs hm' hf
  have hnul : NullSingletonClass μ := by
    refine ⟨fun x => ?_⟩
    by_contra h
    have hx : x ∈ atoms μ := pos_iff_ne_zero.mpr h
    exact not_atomic hl hp hn (fun i => (hg i).gen) hs hm hc
      (supported_on_atoms hl hp hn (fun i => (hg i).gen) hm' ho hx)
  have hno := no_reconstruction hl hp hn hdiam hg hs hm' hf
  have hb : ∀ᵐ p ∂μ, ‖p‖ ≤ B :=
    (live_ae μ).mono fun z hz => support_diameter hl hn hdiam hz
  obtain ⟨h₀,h₂⟩ := isotropic_limit hl hn
  exact ⟨hnul,hno,line_null hno hb h₀ h₂⟩

end Directions.BandGap.Escape28
