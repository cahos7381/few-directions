module

public import Addenda.Asymptotics.Focus29Axes
public import Directions.Classification.Escape28Small

/-!
# Negligible horizontal distances below two directions per point

Joint compactness in the original axes and absence of line masses in
the limit give a finite uniform bound on the number of short pairs.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Filter

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {B q : ℕ} {c : ℝ}

theorem bounded_norm (hc : c < 2) :
    ∃ R : ℝ, ∀ P : Finset ℂ, Wiring.Regular P → Isotropic P →
      ((lines P).card:ℝ) ≤ c*P.card → ∀ x ∈ P, ‖x‖ ≤ R := by
  obtain ⟨a,ha,hh⟩ := gap_constant hc 0
  have hu : c ≤ 2-4*(a:ℝ)⁻¹ := by
    norm_num at hh
    linarith only [hh,inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) a)]
  exact ⟨33*(a:ℝ)^2,fun P hp hi hm => Escape28.radius hp.gen hi ha
    (hm.trans (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)))⟩

theorem clearance (hc : c < 2) (hq : 0 < q) :
    ∃ B N : ℕ, 0 < B ∧
    ∀ P : Finset ℂ, Wiring.Regular P → Isotropic P → N ≤ P.card →
      ((lines P).card:ℝ) ≤ c*P.card → ¬Chief P 2 →
      Bounded P B ∧ Sparse P (1/(B:ℝ)) (P.card/q) := by
  obtain ⟨R,hR⟩ := bounded_norm hc
  by_contra! hh
  choose P hp hi hn hm h₀ h₁ using fun i : ℕ =>
    hh (i+1) (i+1) (Nat.succ_pos _)
  have ht : Tendsto (fun i => (P i).card) atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hn i)) tendsto_id
  obtain ⟨φ,μ,Λ,hφ,hl⟩ := Escape28.normalized
    (fun i => card_pos.mp ((Nat.succ_pos _).trans_le (hn i))) ht hp hi
    (fun i => hR _ (hp i) (hi i) (hm i)) h₀ (OpenAngle28.upper hm) hc
  obtain ⟨r,hr,hs⟩ := hl.sparse hq
  have hf := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hφ.tendsto_atTop
  obtain ⟨j,hj,hj',hj''⟩ := (hs.and ((hf.eventually (eventually_gt_atTop R)).and
    (hf.eventually (eventually_gt_atTop r⁻¹)))).exists
  change R < (φ j:ℝ) at hj'
  change r⁻¹ < (φ j:ℝ) at hj''
  have hl' : 1/((φ j+1:ℕ):ℝ) ≤ r := by
    rw [one_div,inv_le_comm₀ (by positivity) hr]
    push_cast
    linarith only [hj'']
  apply h₁ (φ j)
  · intro x hx
    have hu : ‖x‖ ≤ ((φ j+1:ℕ):ℝ) :=
      (hl.bounded j x hx).trans (by push_cast; linarith only [hj'])
    exact ⟨(Complex.abs_re_le_norm x).trans hu,(Complex.abs_im_le_norm x).trans hu⟩
  exact hj.mono hl'

theorem short_pairs (hB : 0 < B) (hs : Sparse P (1/(B:ℝ)) (P.card/q))
    (he : E ⊆ Sectors.pairs P) (ht : ∀ e ∈ E, ¬Long P B e) :
    q*E.card ≤ P.card^2 := by
  have hh : E ⊆ steep P (1/(B:ℝ)) := by
    intro e hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (he hx)
    refine mem_filter.mpr ⟨h₁,?_⟩
    have hv := lt_of_not_ge fun h => ht e hx ⟨he hx,h⟩
    change 4*τ B > e.2.re-e.1.re at hv
    rw [show 4*τ B = 1/(B:ℝ) by unfold τ; field_simp] at hv
    simp only [det,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_sub_neg]
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h₂)]
    exact hv.le
  apply (Nat.mul_le_mul_left q ((card_le_card hh).trans hs.steep)).trans
  rw [sq,mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

end Directions.BandGap.Escape28.Clock.Focus
