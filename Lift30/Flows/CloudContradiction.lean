module

public import Lift30.Flows.CloudWitness

/-! # Contradiction from a single selected sequence of spatial windows -/

@[expose] public section
noncomputable section
namespace Lift30

open Filter Topology

variable {I J : Type*} {K : Set MacroPoint} {S : Set ℝ} {F : ℝ → ℝ}
    {δ η ε β γ s t r : ℝ} {k : ℕ → J}
    {τ : J → ℝ} {W : Set J} {L : ℕ → Finset J}

namespace PairCloud
variable (D : PairCloud I J)

theorem no_witness (hK : IsCompact K) (hl : D.LowerMass K) (hu : D.UpperMass K)
    (hm : D.MeanApprox F) (hF : Continuous F)
    (hs : ∀ v ∈ S, |v| ≤ 1)
    (hfull : ∀ x v, |x| < 5 → v ∈ S → ∃ a b, (x,v,a,b) ∈ K)
    (hs₁ : s ∈ S) (hs₂ : t ∈ S) (hs₃ : r ∈ S) (hst : s ≠ t) (hsr : s ≠ r) (htr : t ≠ r)
    (hδ : 0 < δ) (hη : 0 < η) (hr : D.RichLabel k δ η)
    (hβ : 0 < β) (hγ : 0 < γ)
    (ht : ∀ n j, D.t n j = τ j/D.radius n)
    (hL : ∀ n j, j ∈ L n → j ∈ W ∧ |τ j| ≤ D.radius n)
    (hunit : ∀ n, HeavyBound τ (D.c n) W (D.radius n) 1)
    (hwitness : ∀ n, SingleWitness τ (D.c n) W (L n) (D.radius n) β γ (k n)) :
    False := by
  have hsup := D.macro_support hK hl hm hF hs hfull
  obtain ⟨a,b,c,hpoly⟩ := hsup.quadratic hs₁ hs₂ hs₃ hst hsr htr
  let Q := fun x : ℝ => a+b*x+c*x^2
  have hQ : ClockQuadratic Q := ⟨a,b,c,fun _ => rfl⟩
  have hden : 0 < γ^2*β := by positivity
  have heps : 0 < γ^2*β/96 := by positivity
  obtain ⟨n,hpoint,hmean⟩ := ((D.rich_error hK hl hu hm hF hδ hη hr
    (by norm_num : (0:ℝ) < 1/8)).and (hm 1 zero_lt_one _ heps)).exists
  have htime : ∀ j, |τ j| ≤ D.radius n → |D.t n j| < 3/2 := by
    intro j hj
    rw [ht,abs_div,abs_of_pos (D.pos n)]
    exact ((div_le_one (D.pos n)).mpr hj).trans_lt (by norm_num)
  have huse : ∀ j ∈ L n, |D.t n j| < 3/2 ∧ |D.c n j| ≤ 1 := by
    intro j hj
    obtain ⟨hw,hj'⟩ := hL n j hj
    exact ⟨htime j hj',hunit n j hw hj'⟩
  have hsum : (∑ j ∈ L n, |D.c n j-Q (τ j/D.radius n)|) < γ^2*β/96*D.radius n := by
    apply lt_of_eq_of_lt _ (hmean (L n) huse)
    apply Finset.sum_congr rfl
    intro j hj
    rw [hpoly _ (huse j hj).1,ht]
  apply (hwitness n).not_both_small hQ
  · rw [hpoly _ (htime _ (hwitness n).2.1),ht] at hpoint
    exact hpoint
  · have hsmall := (div_lt_iff₀ (D.pos n)).mpr hsum
    have hmul := mul_lt_mul_of_pos_left hsmall (by positivity : 0 < 12/(γ^2*β))
    exact hmul.trans_eq (by field_simp; ring)

end PairCloud

end Lift30
