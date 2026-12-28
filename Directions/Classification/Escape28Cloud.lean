module

public import Directions.Classification.Escape28Trim
public import Directions.Reduction.FrostCloud

/-!
# A cloud with exponent one after removing a vanishing fraction of observers
-/

@[expose] public section
noncomputable section

open Finset Complex MeasureTheory Filter Metric
open scoped Classical Topology

namespace Directions.BandGap.Escape28
open Wiring Wiring.Sectors

variable {S G : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {B c C : ℝ}

theorem Limit.fixed_count (h : Limit S μ Λ B c) (hC : 0 < C)
    (hμ : ∀ z : ℂ, ∀ t : ℝ, 0 < t → μ.real (closedBall z t) ≤ C*t)
    (z : ℂ) (t : ℝ) (ht : 0 < t) : ∀ᶠ i in atTop,
    (((S i).filter fun p => ‖p-z‖ ≤ t).card : ℝ) ≤ 4*C*(S i).card*t := by
  have := h.probability
  by_contra he
  obtain ⟨φ,hφ,hb⟩ := extraction_of_frequently_atTop (not_eventually.mp he)
  push Not at hb
  let A := fun i => (S (φ i)).filter fun p => ‖p-z‖ ≤ t
  have ha : Captured A (closedBall z t) := by
    intro ψ _ y hy x hx
    apply isClosed_closedBall.mem_of_tendsto hx
    refine Eventually.of_forall fun i => ?_
    rw [mem_closedBall,dist_eq_norm]
    exact (mem_filter.mp (hy i)).2
  have hq : 0 < 4*C*t := by positivity
  have hn (i : ℕ) : ((S (φ i)).card : ℝ) ≤ (4*C*t)⁻¹*(A i).card := by
    rw [le_inv_mul_iff₀ hq]
    unfold A
    linarith only [hb i]
  have hl : EmpiricalLimit (S ∘ φ) μ := fun f hf => (h.limit f hf).comp hφ.tendsto_atTop
  have hm := captured_mass (fun i => h.nonempty (φ i)) hl (fun i => h.bounded (φ i))
    isClosed_closedBall (fun _ => filter_subset _ _) ha (inv_pos.mpr hq) hn
  rw [mul_assoc,inv_mul_eq_div,← mul_div_assoc,le_div_iff₀ hq] at hm
  have hh := hμ z t ht
  have hpos := mul_pos hC ht
  linarith

theorem Trim.cloud (h : Trim S G) (hl : Limit S μ Λ B c) (ht : LogTight S G) :
    ∃ M : ℝ, Frost.Cloud atTop G G μ M 1 B := by
  have := hl.probability
  obtain ⟨C,hC,hh⟩ := hl.linear
  have he := h.empirical hl.nonempty hl.bounded hl.limit
  refine ⟨8*C,by positivity,zero_lt_one,h.size hl.size,Eventually.of_forall (fun _ => Subset.rfl),
    ⟨?_,?_⟩,Eventually.of_forall (fun i p hp => hl.bounded i p (h.sub i hp)),
    Tint.bounded hl.nonempty hl.bounded hl.limit,real_empirical_limit he⟩
  · intro z t hp
    filter_upwards [hl.fixed_count hC hh z t hp, h.half] with i hi hn
    refine le_max_of_le_right ?_
    rw [Real.rpow_one]
    apply le_trans ((Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (h.sub i)))).trans hi)
    have hn' : ((S i).card : ℝ) ≤ 2*(G i).card := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_left hn' (show 0 ≤ C*t by positivity)]
  intro ε hε
  obtain ⟨R,hR,hr⟩ := ht 1 zero_lt_one (ε/2) (by positivity)
  refine ⟨R,hR,?_⟩
  filter_upwards [h.half] with i hi
  intro z hz r hp hr'
  apply le_trans (hr i z hz _ (h.sub i) (fun y => ‖y-z‖) (by simp) _ hp hr')
  have hn : ((S i).card : ℝ) ≤ 2*(G i).card := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_left hn hε.le]

theorem Trim.nochief (h : Trim S G) (hl : Limit S μ Λ B c) (hc : c < 2) :
    ∀ᶠ i in atTop, ¬ Chief (G i) 2 := by
  obtain ⟨D,a,_,_,hh⟩ := hl.fixed hc
  obtain ⟨C,_,he⟩ := hh 1 (by decide)
  filter_upwards [hl.size.eventually (eventually_ge_atTop (max 8 (Sift.curveLimit 4))), he, h.half]
    with i hi hf hn
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hi
  rintro ⟨X,hx,ho,hh,-⟩
  exact Sift.exclude_conic (hl.regular i).gen (by omega) hf.1.lines (hl.nochief i) h₂
    (hx.trans (h.sub i)) (by omega) ho

theorem Limit.cloud (h : Limit S μ Λ B c) (hc : c < 2) :
    ∃ (G : ℕ → Finset ℂ) (M : ℝ), Trim S G ∧ Frost.Cloud atTop G G μ M 1 B ∧
      (∀ i, Regular (G i)) ∧ (∀ᶠ i in atTop, ¬ Chief (G i) 2) ∧ OpenAngle28.Upper G c := by
  obtain ⟨C,_,J,hh⟩ := h.trim hc (show 0 < 2 by decide)
  let G := fun i => kept (S i) (Real.exp (-(C:ℝ))) 2 J
  have ht : Trim S G := ⟨fun _ => filter_subset _ _,hh⟩
  obtain ⟨M,hm⟩ := ht.cloud h (kept_tight _ _ _ (by decide))
  exact ⟨G,M,ht,hm,fun i => ⟨(h.regular i).gen.mono (ht.sub i),
    (h.regular i).sep.mono (coe_subset.mpr (ht.sub i))⟩,ht.nochief h hc,ht.direction h⟩

end Directions.BandGap.Escape28
