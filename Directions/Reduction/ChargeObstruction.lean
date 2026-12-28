module

public import Directions.Reduction.ChargeWeighted

/-!
# Every nontrivial positive cluster system reaches the three-halves threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Charge

open Occupancy

variable {P V A B D C : Finset ℂ} {o a b c d e x y z u v : ℂ} {w M : ℂ → ℕ}

theorem heavy_site (hn : ¬Collinear ℝ (V : Set ℂ)) (hm : capacity V w M)
    (hp : ∀ x∈V, 1 ≤ w x) (ho : o∈V) (hw : 2 ≤ w o) :
    (∑ x∈V, w x) + 2*(codes V).card + w o ≤ (∑ d∈codes V, M d) + 4 := by
  have h₁ := sum_le_sum (fun d hd => arm_charge hm ho hd)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h₁
  have h₂ : (∑ _d∈codes V \ spokes V o, 2) ≤ ∑ d∈codes V \ spokes V o, M d := by
    apply sum_le_sum
    intro d hd
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp (mem_sdiff.mp hd).1
    exact (Nat.add_le_add (hp x hx) (hp y hy)).trans (pair_capacity hm hx hy hxy)
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (spokes_sub ho)] at h₂
  have h₃ := sum_sdiff (f:=M) (spokes_sub ho)
  have h₄ := mass_total ho w
  have h₅ := Nat.mul_le_mul_right (w o - 2) (two_spokes hn ho)
  rw [Nat.mul_sub,Nat.mul_sub] at h₅
  have h₆ := Nat.mul_le_mul_left (spokes V o).card hw
  omega

theorem obstruction
    (hc : ∀ S : Finset ℂ, ¬Collinear ℝ (S : Set ℂ) → (codes S).card + 1 = S.card →
      ∃ o∈S, ∀ x∈S, x ≠ o → ∃ y∈S, ∃ r : ℝ, r < 0 ∧ y-o = r • (x-o))
    {F : ℂ → Finset ℂ} (hg : General P) (hn : ¬Collinear ℝ (V : Set ℂ))
    (hr : represents P V w F) (hd : (↑(codes V) : Set ℂ).PairwiseDisjoint F)
    (hs : ∀ d∈codes V, F d ⊆ codes P)
    (hp : ∀ x∈V, 1 ≤ w x) (ho : o∈V) (hw : 2 ≤ w o) :
    3*(∑ x∈V, w x) + w o ≤ 2*(lines P).card + 4 := by
  have h₁ := heavy_site hn (represented hg hr) hp ho hw
  have h₂ := weighted hc hn (represented hg hr)
  have h₃ := total_range hd hs
  rw [card_lines V] at h₃
  omega

theorem singleton_sites
    (hc : ∀ S : Finset ℂ, ¬Collinear ℝ (S : Set ℂ) → (codes S).card + 1 = S.card →
      ∃ o∈S, ∀ x∈S, x ≠ o → ∃ y∈S, ∃ r : ℝ, r < 0 ∧ y-o = r • (x-o))
    {F : ℂ → Finset ℂ} (hg : General P) (hn : ¬Collinear ℝ (V : Set ℂ))
    (hr : represents P V w F) (hd : (↑(codes V) : Set ℂ).PairwiseDisjoint F)
    (hs : ∀ d∈codes V, F d ⊆ codes P)
    (hp : ∀ x∈V, 1 ≤ w x) (he : P.card ≤ ∑ x∈V, w x)
    (hm : 2*(lines P).card + 2 < 3*P.card) :
    ∀ x∈V, w x = 1 := by
  intro x hx
  by_cases hw : 2 ≤ w x
  · have h := obstruction hc hg hn hr hd hs hp hx hw
    omega
  have := hp x hx
  omega

end Charge
end Directions
