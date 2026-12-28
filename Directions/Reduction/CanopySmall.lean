module

public import Directions.Reduction.CanopyWeight

/-!
# Uniform logarithmic bounds for small portions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Canopy

open Filter MeasureTheory Frost Fekete BandGap
open scoped Classical Topology
variable {Q R S T : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β : ℝ} {φ ψ : ℕ → ℕ} {x v : ℂ} {b : ℕ → ℕ}


open HarmonicView
variable {ε : ℝ} {K : Set ℂ}

theorem upper_box (B : ℝ) (hk : IsCompact K) :
    ∃ M : ℝ, 1≤M ∧ ∀ v∈K, ∀ z : ℂ, ‖z‖≤B → ∀ y : ℂ, ‖y‖≤B →
      Real.log (Frost.gap v z y) ≤ M := by
  obtain ⟨M,hM⟩ := compact_log_bound hk B one_pos
  refine ⟨max 1 M, le_max_left .., ?_⟩
  intro v hv z hz y hy
  apply le_trans _ (le_max_right ..)
  refine le_trans (b:=smoothLog 1 (Frost.gap v z) y) ?_ (le_trans
    (le_abs_self _) (hM v hv z hz y hy))
  rcases (norm_nonneg (Plex.project v z-Plex.project v y)).eq_or_lt with he|he
  · change 0 = Frost.gap v z y at he
    simp [smoothLog,←he]
  exact Real.log_le_log he (le_max_right ..)

theorem positive_cut {a : ℝ} (ha : 1≤a) (he : 0<ε) :
    0<ε/a ∧ ∀ t : ℝ, t<ε/a → a*t<ε := by
  have hap : 0<a := lt_of_lt_of_le one_pos ha
  exact ⟨by positivity,fun t ht => by rw [mul_comm]; exact (lt_div_iff₀ hap).mp ht⟩

theorem small_potential (hc : 0<α) (C B : ℝ) (hv : v.im≠0) (he : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧
      ∀ {P I : ℕ → Finset ℂ} {ν : Measure ℂ} [IsFiniteMeasure ν],
        Cloud atTop P I ν C α B → ν.real Set.univ<δ →
          ∀ z : ℂ, ‖z‖≤B → |U ν v z|<ε := by
  obtain ⟨r,hr,_,ht⟩ := small_radius hc C (Frost.gain v) (half_pos he)
  obtain ⟨M,hM⟩ := compact_log_bound (isCompact_singleton (x:=v)) B hr
  obtain ⟨hd,hd'⟩ := positive_cut (le_max_left 1 M) (half_pos he)
  refine ⟨_,hd,?_⟩
  intro P I ν hν h hb z hz
  have hi : |∫ x, smoothLog r (Frost.gap v z) x ∂ν| < ε/2 := by
    rw [← Real.norm_eq_abs]
    apply lt_of_le_of_lt _ (hd' _ hb)
    apply norm_integral_le_of_norm_le_const
    filter_upwards [h.compact] with y hy using
      (Real.norm_eq_abs _).le.trans
        ((hM v (Set.mem_singleton v) z hz y hy).trans (le_max_right ..))
  have hj := (h.integral_error (positive_gain v) (gain_bound hv z) (gap_left v z) hr).2
  unfold U
  exact abs_lt.mpr (by constructor <;> linarith only [ht,abs_le.mp hj,abs_lt.mp hi])

theorem small_upper (B : ℝ) (hk : IsCompact K) (he : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧
      ∀ {P I : ℕ → Finset ℂ} {ν : Measure ℂ} [IsFiniteMeasure ν],
        Cloud atTop P I ν C α B → ν.real Set.univ<δ →
          ∀ v∈K, v.im≠0 → ∀ z : ℂ, ‖z‖≤B → U ν v z<ε := by
  obtain ⟨M,hM,hu⟩ := upper_box B hk
  obtain ⟨hd,hd'⟩ := positive_cut hM he
  refine ⟨_,hd,?_⟩
  intro P I ν hν h hb v hv hn z hz
  have hi := integral_mono_ae (view_log h hn z) (integrable_const M)
    (h.compact.mono (fun y hy => hu v hv z hz y hy))
  rw [integral_const,smul_eq_mul,mul_comm] at hi
  exact hi.trans_lt (hd' _ hb)

end Canopy

end Directions
