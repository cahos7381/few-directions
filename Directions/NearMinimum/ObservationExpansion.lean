module

public import Directions.NearMinimum.ObservationBill

/-!
# Expansion without restrictions on the shapes or intersections of distinct triangles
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
namespace Sample
variable (cfg : Sample P I T V)
include cfg

theorem compare (hc : Sparse P c) (hm : ∀ k, (group I T k).card ≤ M) :
    (mass I V)^2 ≤ 2*(observations I T V).card*c*I.card^2 ∨
    (mass I V)^10 ≤ 2^21*(observations I T V).card^5*M*P.card^6*additive P*I.card^5 := by
  have h₁ := total_sq I T V
  have h₂ := divide I T V
  have h₃ := cfg.different hc
  let K := (observations I T V).card
  by_cases h : (mass I V)^2 ≤ 2*K*c*I.card^2
  · exact Or.inl h
  right
  have hl : (mass I V)^2 ≤ 2*K*together I T V := by
    change ¬_ ≤ 2*(observations I T V).card*c*I.card^2 at h
    unfold K
    linarith only [h₁,Nat.mul_le_mul_left (observations I T V).card h₂,
      Nat.mul_le_mul_left (observations I T V).card h₃,h]
  calc
    _ = ((mass I V)^2)^5 := by ring
    _ ≤ (2*K*together I T V)^5 := Nat.pow_le_pow_left hl _
    _ = (2*K)^5*(together I T V)^5 := mul_pow ..
    _ ≤ _ := (Nat.mul_le_mul_left _ (cfg.class_bound hm)).trans_eq (by unfold K;ring)

theorem expansion (hc : Sparse P c) :
    (mass I V)^2 ≤ 2*(observations I T V).card*c*I.card^2 ∨
    (mass I V)^10 ≤ 2^21*(observations I T V).card^5*(min I.card P.card)*P.card^6*
      additive P*I.card^5 := cfg.compare hc cfg.group_size

theorem dense (hc : Sparse P c) (hm : I.card*P.card ≤ g*mass I V)
    (hr : 0<I.card) (hn : 0<P.card) :
    P.card^2 ≤ 2*g^2*(observations I T V).card*c ∨
    I.card^5*P.card^4 ≤ 2^21*g^10*(observations I T V).card^5*
      (min I.card P.card)*additive P := by
  rcases cfg.expansion hc with h|h
  · left
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hr 2)
    linarith only [Nat.pow_le_pow_left hm 2,Nat.mul_le_mul_left (g^2) h]
  right
  apply Nat.le_of_mul_le_mul_left _ (show 0<I.card^5*P.card^6 by positivity)
  linarith only [Nat.pow_le_pow_left hm 10,Nat.mul_le_mul_left (g^10) h]

theorem no_six (hc : NoSix P) (hm : I.card*P.card ≤ g*mass I V)
    (hr : 0<I.card) (hn : 0<P.card) :
    P.card^2 ≤ 4*g^2*(observations I T V).card ∨
    I.card^5*P.card^2 ≤ 2^23*g^10*(observations I T V).card^5*(min I.card P.card) := by
  rcases cfg.dense (show Sparse P 2 from hc) hm hr hn with h|h
  · left;linarith only [h]
  right
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hn 2)
  linarith only [h,Nat.mul_le_mul_left (g^10*(observations I T V).card^5*
    min I.card P.card) (additive_small cfg.gen hc)]

end Sample

end Observers

end Directions
