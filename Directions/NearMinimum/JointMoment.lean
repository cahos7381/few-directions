module

public import Directions.NearMinimum.JointOutside

/-!
# A second moment converts individual row maxima to one common conic
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Observers

open Corners Grid Views Views.Spread Dilations
open scoped Classical

variable {P S O X Y : Finset ℂ} {a b d : Tri} {p q x y u v z w : ℂ}
    {I J : Finset ℕ} {V U : ℕ → Finset ℂ} {T : ℕ → Tri}
    {i j n m N r c K L H h g B M : ℕ} {k : Key} {F : PlaneMap}
    {e f : ℕ × ℂ}
    {D : Finset ℝ} {Z : Finset Direction} {A b₀ H₀ : ℕ}
    {G W : ℕ → Finset ℂ} {R J₀ C : ℕ}
namespace Sample
variable (cfg : Sample P I T V)
include cfg

theorem intersections (hc : ∀ i ∈ I, Best P (T i) (V i) (G i)) (hi : i ∈ I) :
    ∑ j ∈ I, ((V i ∩ G i) ∩ (V j ∩ G j)).card ≤ 4*I.card + onTrace I T V (G i) := by
  have h (j) (hj : j ∈ I) : ((V i ∩ G i) ∩ (V j ∩ G j)).card ≤
      4 + if (T j).pts ⊆ G i then (V j ∩ G i).card else 0 := by
    by_cases he : G i=G j
    · rw [ite_eq_left ((hc j hj).through.trans (le_of_eq he.symm)),he]
      exact (card_le_card inter_subset_right).trans (Nat.le_add_left ..)
    apply le_trans _ (Nat.le_add_right ..)
    by_contra! ht
    have hs : (V i ∩ G i) ∩ (V j ∩ G j) ⊆ G i ∩ G j :=
      inter_subset_inter inter_subset_right inter_subset_right
    exact he (Full.same cfg.gen (hc i hi).support (hc j hj).support
      (ht.trans_le (card_le_card hs)))
  apply (sum_le_sum h).trans_eq
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm I.card,←sum_filter]
  rfl

theorem moment (hr : 0<I.card) :
    ∃ X, Full P X ∧ (outside I T V).card^2 ≤
      P.card*I.card^3*(4*I.card+onTrace I T V X) := by
  choose! G hG using fun i hi => choose_best (cfg.triangles i hi) (cfg.sub i hi)
  obtain ⟨i,hi,ht⟩ := exists_max_image I (fun i => onTrace I T V (G i)) (card_pos.mp hr)
  refine ⟨G i,(hG i hi).support,?_⟩
  have hw := weighted I P (fun i => V i ∩ G i) (fun _ => 1)
    (fun i h => inter_subset_left.trans (cfg.sub i h))
  simp only [sum_const,smul_eq_mul,mul_one,one_pow] at hw
  have hs : (∑ i ∈ I, (V i ∩ G i).card)^2 ≤
      P.card*(I.card*(4*I.card+onTrace I T V (G i))) := by
    apply hw.trans
    apply Nat.mul_le_mul_left
    rw [←smul_eq_mul,←sum_const]
    exact sum_le_sum (fun j hj => (cfg.intersections hG hj).trans (Nat.add_le_add_left
      (ht j hj) _))
  apply (Nat.pow_le_pow_left (cfg.outside_sum hG) 2).trans
  rw [mul_pow]
  exact (Nat.mul_le_mul_right _ hs).trans_eq (by ring)

end Sample

end Observers

end Directions
