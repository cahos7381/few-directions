module

public import Directions.Reduction.BaryMean

/-!
# Extra multiplicity along a whole family of directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Bary

open scoped Classical
open Wiring Jet Polynomial
variable {P S A T : Finset ℂ} {x y z p q a b : ℂ} {t u d : ℝ}
  {n m k i j r : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

def inside (P S : Finset ℂ) (D : Finset ℝ) := ∀ t ∈ D, activeSet P t ⊆ S

theorem divisible (hp : Regular P)
    (h : inside P S D) (j : ℕ) :
    packet (slopeSet P \ D) * packet D ^ 3 ∣ mix P S j := by
  have hc : IsCoprime (packet (slopeSet P \ D)) (packet D) := by
    apply IsCoprime.prod_left
    intro a ha
    apply IsCoprime.prod_right
    intro b hb
    apply isCoprime_X_sub_C_of_isUnit_sub
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun he => (mem_sdiff.mp ha).2 (he ▸ hb)))
  apply hc.pow_right.mul_dvd
  · apply Finset.prod_dvd_of_coprime
    · exact fun a _ b _ hn => isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn))
    intro a ha
    exact dvd_iff_isRoot.mpr (on_nodes hp (mem_sdiff.mp ha).1 S j)
  unfold packet
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · exact fun a _ b _ hn => (isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn))).pow
  exact fun a ha => triple hp (h a ha) j

theorem shifted (hp : Regular P) (hr : Index P r) (hd : D ⊆ slopeSet P)
    (h : inside P S D) (hk : j + S.card < r + 2*D.card) :
    mix P S j = 0 := by
  by_contra hn
  have hh := (natDegree_le_of_dvd (divisible hp h j) hn).trans (bound hp S j)
  rw [natDegree_mul (packet_ne _) (pow_ne_zero 3 (packet_ne _)),natDegree_pow,packet_degree,
    packet_degree,card_sdiff_of_subset hd] at hh
  unfold Index at hr
  omega

end Bary

end Directions
