module

public import Directions.Reduction.FrostFinite

/-!
# Fixed-radius disk estimates and uniform integrability of discrete logarithms

A single finite-sample power bound implies both conditions. Keeping the two
conditions separate also permits logarithmically controlled discrete tails
when the limiting measure itself has a power bound.
-/

@[expose] public section
noncomputable section

open Finset Complex MeasureTheory Filter
open scoped Classical Topology

namespace Directions.Frost

variable {P A : Finset ℂ} {x y z : ℂ} {C α D r R u v ε : ℝ} {d : ℂ → ℝ}

theorem compare_cutoff (hr : 0 < r) (hR : 0 < R) (hD : 0 < D)
    (hu : 0 < u) (hd : u ≤ D*v) (hs : D*r ≤ R) :
    Frost.cutoff r v ≤ Frost.cutoff R u := by
  have hv := pos_of_mul_pos_right (hu.trans_le hd) hD.le
  rcases le_total r v with h|h
  · rw [Frost.cutoff,max_eq_right h,sub_self]
    exact Frost.cutoff_nonneg hu
  · have h₁ : r*u ≤ R*v := by
      linarith only [mul_le_mul_of_nonneg_left hd hr.le,mul_le_mul_of_nonneg_right hs hv.le]
    have h₂ := Real.log_le_log (mul_pos hr hu) h₁
    rw [Real.log_mul hr.ne' hu.ne',Real.log_mul hR.ne' hv.ne'] at h₂
    rw [Frost.cutoff,Frost.cutoff,max_eq_left h]
    linarith [Real.log_le_log hR (le_max_left R u)]

theorem discrete_error_of_cutoff (hz : z ∈ P) (hD : 0 < D) (hd : ∀ x : ℂ, ‖x-z‖ ≤ D*d x)
    (h₀ : d z = 0) (hr : 0 < r)
    (hb : (∑ y ∈ A.erase z, Frost.cutoff r (d y)) ≤ ε*P.card) :
    |Frost.average P.card A (fun x => Real.log (max r (d x))) -
      Frost.potential P.card A z d| ≤ ε + |Real.log r|/P.card := by
  have hn : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨z,hz⟩
  have hh : 0 ≤ ∑ x ∈ A.erase z, Frost.cutoff r (d x) := by
    apply sum_nonneg
    intro x hx
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (mem_erase.mp hx).1)
    exact Frost.cutoff_nonneg (pos_of_mul_pos_right (hp.trans_le (hd _)) hD.le)
  have hl : |(∑ x ∈ A.erase z, Real.log (max r (d x))) -
      ∑ x ∈ A.erase z, Real.log (d x)| ≤ ε*P.card := by
    unfold Frost.cutoff at hh
    rw [← sum_sub_distrib,abs_of_nonneg hh]
    exact hb
  unfold Frost.potential Frost.average
  rw [← sub_div,abs_div,abs_of_pos hn,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
  by_cases h' : z ∈ A
  · rw [← sum_erase_add _ _ h',h₀,max_eq_left hr.le,add_sub_right_comm]
    exact (abs_add_le ..).trans (add_le_add_left hl _)
  rw [erase_eq_of_notMem h'] at hl ⊢
  exact hl.trans (le_add_of_nonneg_right (abs_nonneg _))


variable {ι κ : Type*} {L : Filter ι} {M : Filter κ} {S : ι → Finset ℂ}

/-- Pointwise-in-radius disk counts suffice for weak limits. The second
condition supplies all truncation errors uniformly in the observer. -/
structure Counts (L : Filter ι) (S : ι → Finset ℂ) (C α : ℝ) : Prop where
  fixed : ∀ z : ℂ, ∀ t : ℝ, 0 < t → ∀ᶠ i in L,
    (((S i).filter fun p => ‖p-z‖ ≤ t).card:ℝ) ≤ max 1 (C * (S i).card * t^α)
  logs : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in L,
    ∀ z ∈ S i, ∀ r : ℝ, 0 < r → r ≤ R →
      (∑ y ∈ (S i).erase z, cutoff r ‖y-z‖) ≤ ε*(S i).card

theorem Counts.along (h : Counts L S C α) {φ : κ → ι} (hf : Tendsto φ M L) :
    Counts M (S ∘ φ) C α := by
  refine ⟨fun z t ht => hf.eventually (h.fixed z t ht),?_⟩
  intro ε he
  obtain ⟨R,hR,hh⟩ := h.logs ε he
  exact ⟨R,hR,hf.eventually hh⟩

theorem Counts.of_disk (hc : 0 < C) (ha : 0 < α)
    (h : ∀ᶠ i in L, DiskCount (S i) C α) : Counts L S C α := by
  refine ⟨fun z t ht => h.mono fun i hi => hi z t ht.le,?_⟩
  intro ε he
  have hl : Tendsto (fun r : ℝ => C*(r^α/α)) (𝓝[>] 0) (𝓝 0) := by
    have h₁ : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa [Real.zero_rpow ha.ne'] using ((h₁.rpow_const (Or.inr ha.le)).div_const α).const_mul C
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨R,hR,hsmall⟩ := (hpos.and (hl.eventually_lt_const he)).exists
  refine ⟨R,hR,?_⟩
  filter_upwards [h] with i hi
  intro z hz r hr hr'
  have hb := (finite_log_bound hi hc ha hz (Finset.Subset.refl _) one_pos
    (d := fun y => ‖y-z‖) (fun _ => by simp) (by fun_prop) hr).2
  have hs : C*(r^α/α) ≤ ε :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow hr.le hr' ha.le) ha.le) hc.le).trans hsmall.le
  rw [Real.one_rpow,mul_one] at hb
  have hx := mul_le_mul_of_nonneg_right hs (show 0 ≤ ((S i).card:ℝ) by positivity)
  exact hb.trans (by linarith only [hx])

theorem Counts.distorted (h : Counts L S C α) (hD : 0 < D) (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in L, ∀ z ∈ S i, ∀ A ⊆ S i, ∀ d : ℂ → ℝ,
      (∀ x, ‖x-z‖ ≤ D*d x) → ∀ r : ℝ, 0 < r → r ≤ R →
        (∑ y ∈ A.erase z, cutoff r (d y)) ≤ ε*(S i).card := by
  obtain ⟨R,hR,hh⟩ := h.logs ε he
  refine ⟨R/D,div_pos hR hD,?_⟩
  filter_upwards [hh] with i hi
  intro z hz A hA d hd r hr hr'
  apply le_trans _ (hi z hz R hR le_rfl)
  rw [le_div_iff₀ hD,mul_comm] at hr'
  apply le_trans (b := ∑ y ∈ A.erase z, cutoff R ‖y-z‖)
  · exact sum_le_sum fun y hy => compare_cutoff hr hR hD
      (norm_pos_iff.mpr (sub_ne_zero.mpr (mem_erase.mp hy).1)) (hd y) hr'
  exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ hA)
    fun _ hy _ => cutoff_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr (mem_erase.mp hy).1))

end Directions.Frost
