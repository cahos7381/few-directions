module

public import Directions.Rigidity.OrchardRates

/-!
# One sublinear-rank perturbation realizes the rate
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Orchard

open Filter MeasureTheory Set Mantle
open scoped Classical Topology
variable {Q R S : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β b c : ℝ} {x v : ℂ} {A D f g : ℂ → ℝ}
    {W Y : Set ℂ} {F : ℂ → ℂ}

open Canopy Fekete Bearing Frost Plex BandGap
variable {H : ℕ → Finset ℂ} {t : ℕ → ℂ} {l r φ : ℕ → ℕ}
  {ω : ℕ → ℂ → ℂ} {E M T : ℝ}

variable {a : ℕ → ℂ → ℂ} {d : ℝ}

def Hit (Q R : ℕ → Finset ℂ) (l r : ℕ → ℕ) (E : ℝ) (t : ℕ → ℂ)
    (a : ℕ → ℂ → ℂ) (d : ℝ) (Z : (i : ℕ) → Matrix (Fin (l i)) (Fin (l i)) ℂ) : Prop :=
  Thin atTop Q r ∧ 0≤E ∧ (∀ i, Allowed (Q i).card (r i) E (Z i)) ∧
    (∀ i, (hankelOn (R i) (t i) (a i) (l i) + Z i).det ≠ 0) ∧
    Tendsto (fun i => Real.log ‖(hankelOn (R i) (t i) (a i) (l i) + Z i).det‖ /
      ((Q i).card:ℝ)^2) atTop (𝓝 d)

theorem select (h : Attained Q R l t a d) (hu : Dominates Q R l t a d)
    (hq : ∀ᶠ i in atTop, 0<((Q i).card:ℝ)) :
    ∃ (φ r : ℕ → ℕ) (E : ℝ) (Z : (i : ℕ) → Matrix (Fin (l (φ i))) (Fin (l (φ i))) ℂ),
      StrictMono φ ∧ Hit (Q ∘ φ) (R ∘ φ) (l ∘ φ) r E (t ∘ φ) (a ∘ φ) d Z := by
  obtain ⟨r,E,hr,hE,h⟩ := h
  have hm (j : ℕ) := h (d-1/((j:ℝ)+1)) (sub_lt_self _ (by positivity))
  obtain ⟨φ,hφ,hf⟩ := extraction_forall_of_eventually hm
  unfold Reaches at hf
  choose Z hz hL using hf
  have hn (i : ℕ) := (Real.exp_pos _).trans_le (hL i)
  refine ⟨φ,r ∘ φ,E,Z,hφ,hr.comp hφ.tendsto_atTop,hE,hz,fun i => norm_pos_iff.mp (hn i),?_⟩
  simp only [Function.comp_apply]
  rw [tendsto_order]
  constructor
  · intro c hc
    have ht : Tendsto (fun j : ℕ => d-1/((j:ℝ)+1)) atTop (𝓝 d) := by
      simpa using (tendsto_const_nhds (x:=d)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    filter_upwards [ht.eventually (lt_mem_nhds hc), hφ.tendsto_atTop.eventually hq]
      with i hi hp
    apply lt_of_lt_of_le (show c < d-1/((i:ℝ)+1) from hi)
    rw [le_div_iff₀ (by positivity),mul_comm,Real.le_log_iff_exp_le (hn i)]
    exact hL i
  · intro c hc
    obtain ⟨w,hw,hw'⟩ := exists_between hc
    filter_upwards [hφ.tendsto_atTop.eventually (hu hr hE hw),
      hφ.tendsto_atTop.eventually hq] with i hi hp
    apply lt_of_le_of_lt _ hw'
    rw [div_le_iff₀ (by positivity),mul_comm,Real.log_le_iff_le_exp (hn i)]
    exact hi (Z i) (hz i)

variable [IsFiniteMeasure μ]

theorem Patch.hit (h : Patch Q H R μ Λ A D ω C α B)
    (ht : Tendsto t atTop (𝓝 v)) (hv : v.im≠0) (hf : Continuous F)
    (hb : Portion Q l b) (hβ : 0<b) (hl : b<(partMeasure μ A).real Set.univ)
    (hc : SurfaceClear μ) (hF : ∀ x∈live μ, AnalyticAt ℂ F (project v x)) :
    ∃ (φ r : ℕ → ℕ) (E : ℝ) (Z : (i : ℕ) → Matrix (Fin (l (φ i))) (Fin (l (φ i))) ℂ),
      StrictMono φ ∧ Hit (Q ∘ φ) (R ∘ φ) (l ∘ φ) r E (t ∘ φ) (weights Q H R ω F t ∘ φ)
        (exponent μ Λ A D b F v) Z := by
  obtain ⟨ψ,hψ,hu,hlow⟩ := h.trial ht hv hf hb hβ hl
  obtain ⟨φ,r,E,Z,hφ,hZ⟩ := select (hlow hc hF) hu (h.along hψ).points.card_pos
  exact ⟨ψ ∘ φ,r,E,Z,hψ.comp hφ,hZ⟩

end Orchard

end Directions
