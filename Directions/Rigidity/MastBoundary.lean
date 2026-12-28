module

public import Directions.Rigidity.MastData

/-!
# Pointwise upper limit at every nonreal boundary point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mast

open Filter MeasureTheory Set Mantle Plex Frost BandGap Orchard
open scoped Classical Topology
variable {μ ν ρ Λ : Measure ℂ} {σ : Measure ℝ} {S T U : Set ℂ}
  {Q H R L J : ℕ → Finset ℂ} {C α B b E M K W : ℝ} {v z x y : ℂ}
  {P D A : Finset ℂ} {a f g : ℂ → ℝ} {F : ℂ → ℂ} {l r φ : ℕ → ℕ}
  {ω : ℕ → ℂ → ℂ}
open Sail Trace.SampleScreen Trace.LayerBridge Wiring Canopy Fekete
variable {p : Polynomial ℝ} {N s t q : ℝ} {χ : Set ℂ}

variable [IsFiniteMeasure μ]
variable {Z : (i : ℕ) → Matrix (Fin (l i)) (Fin (l i)) ℂ}
  {G : ℕ → ℂ → ℂ}

omit [IsFiniteMeasure μ] in
theorem Samples.available (h : Samples Q H L J μ Λ S T U C α B)
    (hl : b<μ.real (S∪T)) : b<(partMeasure μ (mark (S∪T))).real Set.univ := by
  rwa [part_mark μ (h.left.union h.right),measureReal_restrict_apply_univ]

theorem Samples.raw_above (h : Samples Q H L J μ Λ S T U C α B)
    (hf : Continuous F) (hv : v.im≠0)
    (hl : b<μ.real (S∪T)) (hb : 0<b) (hp : Portion Q l b) (hr : Thin atTop Q r)
    (he : 0≤E) (hz : ∀ i, Allowed (Q i).card (r i) E (Z i))
    (hd : cost μ Λ S T U b F v < M) :
    ∀ᶠ i in atTop, raw Q H L J F l Z v i ≠ 0 →
      Real.log ‖raw Q H L J F l Z v i‖ / ((Q i).card:ℝ)^2 ≤ M := by
  have hu := h.domain.dominates (tendsto_const_nhds (x:=v)) hv hf hp hb (h.available hl) hr he hd
  filter_upwards [hu,h.domain.points.card_pos] with i hi hn hw
  rw [div_le_iff₀' (by positivity),Real.log_le_iff_le_exp (norm_pos_iff.mpr hw)]
  exact hi (Z i) (hz i)

theorem Samples.boundary (h : Samples Q H L J μ Λ S T U C α B)
    (hf : FieldVersion F W N p) (hw : B*K+B<W) (hk : ‖v‖≤K) (hv : v.im≠0)
    (hl : b<μ.real (S∪T)) (hb : 0<b) (hp : Portion Q l b) (hr : Thin atTop Q r)
    (he : 0≤E) (hz : ∀ i, Allowed (Q i).card (r i) E (Z i))
    (hg : matchAt Q H L J F l Z G K) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ i in atTop, G i v ≠ 0 →
      Mantle.score (scale (Q i)) (G i) v ≤ level μ Λ S T U b F v + ε := by
  let d := ε*Real.pi/2
  have hd : 0<d := by unfold d;positivity
  have h1 := h.raw_above hf.global hv hl hb hp hr he hz (lt_add_of_pos_right _ hd)
  have h2 := (h.charge_limit hv).eventually (ge_mem_nhds (lt_add_of_pos_right _ hd))
  filter_upwards [h1,h2,hg,h.domain.points.card_pos] with i hi hj ha hn hG
  have hE := ha.2 v hv
  rw [hE] at hG
  rw [Mantle.score,hE,scale_log hn (left_ne_zero_of_mul hG) (right_ne_zero_of_mul hG),
    ← h.cost_eq hb.le hf hw hk hv]
  refine (div_le_div_of_nonneg_right
    (add_le_add (hi (right_ne_zero_of_mul hG)) hj) Real.pi_pos.le).trans_eq ?_
  unfold d
  field_simp
  ring

end Mast

end Directions
