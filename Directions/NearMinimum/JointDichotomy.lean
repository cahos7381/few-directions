module

public import Directions.NearMinimum.JointMoment

/-!
# Joint conic concentration or a high additive energy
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

theorem joint_expansion (hr : 0<I.card) (ht : ∀ k, (group I T k).card ≤ R) :
    (∃ X, Full P X ∧ (mass I V)^4 ≤
      4*(observations I T V).card^2*P.card*I.card^3*(4*I.card+onTrace I T V X)) ∨
    (mass I V)^10 ≤ 2^21*(observations I T V).card^5*R*P.card^6*additive P*I.card^5 := by
  have h₁ := total_sq I T V
  have h₂ := Nat.mul_le_mul_left (observations I T V).card (divide I T V)
  by_cases h : (mass I V)^2 ≤ 2*(observations I T V).card*(outside I T V).card
  · obtain ⟨X,hx,he⟩ := cfg.moment hr
    left
    refine ⟨X,hx,?_⟩
    linarith only [Nat.pow_le_pow_left h 2,Nat.mul_le_mul_left ((observations I T V).card^2) he]
  right
  have hl : (mass I V)^2 ≤ 2*(observations I T V).card*together I T V := by
    linarith only [h,h₁,h₂]
  calc
    _ = ((mass I V)^2)^5 := by ring
    _ ≤ _ := (Nat.pow_le_pow_left hl 5).trans (by
      rw [mul_pow]
      exact (Nat.mul_le_mul_left _ (cfg.class_bound ht)).trans_eq (by ring))

theorem joint_dense (hm : I.card*P.card ≤ g*mass I V) (hr : P.card ≤ B*I.card)
    (hn : 0<P.card) :
    (∃ X, Full P X ∧ I.card*P.card^3 ≤
      4*g^4*(observations I T V).card^2*(4*I.card+onTrace I T V X)) ∨
    P.card^8 ≤ 2^21*B^4*g^10*(observations I T V).card^5*additive P := by
  have hp : 0<I.card := Nat.pos_of_mul_pos_left (hn.trans_le hr)
  rcases cfg.joint_expansion hp (fun k => (cfg.group_size k).trans (min_le_left ..))
    with ⟨X,hx,h⟩|h
  · left
    refine ⟨X,hx,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (show 0<P.card*I.card^3 by positivity)
    linarith only [Nat.pow_le_pow_left hm 4,Nat.mul_le_mul_left (g^4) h]
  right
  have hk : I.card^4*P.card^4 ≤ 2^21*g^10*(observations I T V).card^5*additive P := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<I.card^6*P.card^6 by positivity)
    linarith only [Nat.pow_le_pow_left hm 10,Nat.mul_le_mul_left (g^10) h]
  linarith only [Nat.mul_le_mul_right (P.card^4) (Nat.pow_le_pow_left hr 4),
    Nat.mul_le_mul_left (B^4) hk]

end Sample

end Observers

end Directions
