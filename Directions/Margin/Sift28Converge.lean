module

public import Directions.Margin.Sift28Dominance
public import Directions.Margin.Sift28Residual

/-!
# Passing from comparable residual samples to a dominated limiting cloud
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

open MeasureTheory Filter Wiring Wiring.Sectors
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {P Q : ℕ → Finset ℂ} {C α : ℝ}

theorem ambient_comp (h : Ambient P μ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Ambient (P ∘ φ) μ :=
  ⟨h.size.comp hφ,fun i => h.nonempty (φ i),fun i => h.regular (φ i),
    fun i => h.isotropic (φ i),fun i => h.bounded (φ i),fun i => h.ratio (φ i),
    fun i => h.nochief (φ i),h.probability,fun f hf => (h.limit f hf).comp hφ,
    h.diffuse,h.graph,h.line⟩

theorem residual_positive (h : Ambient P μ) (hr : ∀ i, Residual (P i) (Q i) C α) :
    ∀ i, 0 < (Q i).card := by
  intro i
  exact Nat.pos_of_mul_pos_left ((card_pos.mpr (h.nonempty i)).trans_le (hr i).half)

theorem residual_size (h : Ambient P μ) (hr : ∀ i, Residual (P i) (Q i) C α) :
    Tendsto (fun i => (Q i).card) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [h.size.eventually (eventually_ge_atTop (2*n))] with i hi
  have hd := (hr i).half
  omega

theorem residual_bound (h : Ambient P μ) (hr : ∀ i, Residual (P i) (Q i) C α) :
    ∀ i, ∀ p ∈ Q i, ‖p‖ ≤ 512 :=
  fun i p hp => h.bounded i p ((hr i).sub hp)

theorem retained_of_convergence (h : Ambient P μ) (hC : 0 < C) (hα : 0 < α)
    (hr : ∀ i, Residual (P i) (Q i) C α)
    (hν : IsProbabilityMeasure ν) (hl : EmpiricalLimit Q ν) : Retained Q ν C α := by
  have := h.probability
  have := h.diffuse
  have he := sub_empirical_le h.limit hl (fun i => (hr i).sub) (by norm_num : (0:ℝ) < 2)
    (fun i => by exact_mod_cast (hr i).half)
  have hp := residual_positive h hr
  have ht := residual_size h hr
  have hb := residual_bound h hr
  refine ⟨ht,hp,fun i => (hr i).regular,hb,fun i => (hr i).ratio,fun i => (hr i).nochief,
    hν,hl,sub_diffuse he,sub_no_reconstruction he h.graph,sub_line he h.line,?_⟩
  exact ⟨hC,hα,ht,Eventually.of_forall fun _ => Subset.rfl,
    Frost.Counts.of_disk hC hα (Eventually.of_forall fun i => (hr i).count),Eventually.of_forall hb,
    bounded_limit hl (fun i => card_pos.mp (hp i)) hb,real_empirical_limit hl⟩

theorem retained_of_tail (h : Ambient P μ) (hC : 0 < C) (hα : 0 < α)
    (hr : ∀ᶠ i in atTop, ∃ S, Residual (P i) S C α) :
    ∃ (Q : ℕ → Finset ℂ) (ν : Measure ℂ), Retained Q ν C α := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hr
  let ψ := fun i : ℕ => N+i
  have hψ : Tendsto ψ atTop atTop := tendsto_atTop_mono (fun i => Nat.le_add_left i N) tendsto_id
  have h' := ambient_comp h hψ
  choose S hs using fun i : ℕ => hN (ψ i) (Nat.le_add_right N i)
  have hs' : ∀ i, Residual ((P ∘ ψ) i) (S i) C α := hs
  have hp := residual_positive h' hs'
  obtain ⟨φ,ν,hφ,hν,hl⟩ := bounded_subsequence (fun i => card_pos.mp (hp i)) (residual_bound h' hs')
  exact ⟨S ∘ φ,ν,retained_of_convergence (ambient_comp h' hφ.tendsto_atTop) hC hα
    (fun i => hs' (φ i)) hν hl⟩

end Directions.BandGap.Sift
