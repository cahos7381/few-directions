module

public import Addenda.Asymptotics.Power28Limit

/-!
# Keeping the initial mesh fixed while the starting index depends on the limit
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open MeasureTheory Filter
open scoped Topology

variable {S : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {B c D q : ℝ} {a A p : ℕ}

theorem enlarge_sparse {P : Finset ℂ} (h : Sparse P q (P.card/(8*a))) :
    Sparse P q (P.card/a) := by
  intro u hu x hx
  apply (h u hu x hx).trans
  by_cases ha : a = 0
  · simp [ha]
  exact Nat.div_le_div_left (by omega) (by omega)

/-- Version of the mesh trimming argument with a preassigned base.
The index returned here does not enter the final polynomial exponent. -/
theorem trim_at (h : Limit S μ Λ B c) (hc : c < 2) (hp : 0 < p)
    (hD : 0 < D) (hq : 0 < q) (hC : 16*q ≤ 1)
    (hA : 1 ≤ A) (hb : Base D q a (Real.exp (-(A:ℝ))))
    (he : ∀ᶠ i in atTop, Slack (S i) D a q ∧ Sparse (S i) q ((S i).card/(8*a))) :
    ∃ J : ℕ, ∀ k : ℕ, 0 < k → ∀ᶠ i in atTop,
      k*(S i \ kept (S i) (Real.exp (-(A:ℝ))) p J).card ≤ (S i).card := by
  let ρ := Real.exp (-(A:ℝ))
  obtain ⟨J₀,hJ₀⟩ := h.fixed_piles hb.pos hb.unit
  let J := max J₀ (max 16 p)
  refine ⟨J,?_⟩
  intro k hk
  let M := max J (max (16*a) (4*k))
  have hM : 4*k ≤ 2^M := (show 4*k ≤ M by unfold M; omega).trans Nat.lt_two_pow_self.le
  have hj : J ≤ M := le_max_left _ _
  have hfin : ∀ᶠ i in atTop, ∀ j ∈ Icc J M, pile (S i) ρ j = ∅ := by
    apply (eventually_all_finset _).mpr
    intro j hj
    exact hJ₀ j ((le_max_left _ _).trans (mem_Icc.mp hj).1)
  have hclose := h.close hc (show 0 < 2*k by positivity) (show 0 < 6*p by positivity)
  filter_upwards [he,hfin,hclose] with i hi hfi hcl
  have hfresh (j : ℕ) (hjm : M ≤ j) :
      2^j*(fresh (spikes (S i) ρ p) j).card ≤ (S i).card := by
    have h₁ : 16*a ≤ 2^j :=
      (show 16*a ≤ j by unfold M at hjm; omega).trans Nat.lt_two_pow_self.le
    exact fresh_bound hi.1 hD (enlarge_sparse hi.2) hq hC hb hp (by unfold M J at hjm; omega)
      (by unfold M J at hjm; omega) h₁
  have hr := rough_bound hp hfresh hj (fun j h₁ h₂ => hfi j (mem_Icc.mpr ⟨h₁,h₂⟩))
  obtain ⟨l,hl,hl'⟩ := cutoff_index (S i).card hp
  have h₁ : ((S i).card:ℝ) ≤ ((2:ℝ)^l)^(6*p) := by
    rw [← pow_mul,mul_comm l]
    exact_mod_cast hl
  have h₂ := hcl _ (by positivity) h₁
  have hsub := removed hA (show p ≤ J by unfold J; omega)
    (show 16 ≤ J by unfold J; omega) hl'
  have hu := (card_le_card hsub).trans (card_union_le ..)
  have hd := Nat.mul_le_mul_right (rough (S i) ρ p J).card hM
  unfold ρ at hr hd
  linarith only [hr,hd,h₂,Nat.mul_le_mul_left k hu]

end Directions.BandGap.Escape28.Power28

