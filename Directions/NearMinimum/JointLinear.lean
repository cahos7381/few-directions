module

public import Directions.NearMinimum.JointDichotomy

/-!
# A complete conic subconfiguration from linearly many records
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

def linearLimit (B g C : ℕ) :=
  max (32*g^4*C^2) (Progressions.limit (2^21*B^4*g^10*C^5))

theorem onTrace_bound (I : Finset ℕ) (T : ℕ → Tri) (V : ℕ → Finset ℂ) (X : Finset ℂ) :
    onTrace I T V X ≤ I.card*X.card := by
  apply le_trans (b := (contained I T X).card*X.card)
  · exact sum_le_card_nsmul _ _ _ (fun _ _ => card_le_card inter_subset_right)
  exact Nat.mul_le_mul_right _ (card_filter_le ..)

theorem onTrace_mono (I : Finset ℕ) (T : ℕ → Tri) (X : Finset ℂ)
    (hs : ∀ i, U i ⊆ V i) : onTrace I T U X ≤ onTrace I T V X :=
  sum_le_sum (fun i _ => card_le_card (inter_subset_inter (hs i) (Subset.refl _)))

namespace Sample
variable (cfg : Sample P I T V)
include cfg

theorem joint_linear (hm : I.card*P.card ≤ g*mass I V) (hr : P.card ≤ B*I.card)
    (hk : (observations I T V).card ≤ C*P.card) (hn : linearLimit B g C < P.card) :
    ∃ X, Full P X ∧ I.card*P.card ≤ 8*g^4*C^2*onTrace I T V X := by
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  have h₀ := (Nat.zero_le _).trans_lt h₁
  rcases cfg.joint_dense hm hr h₀ with ⟨X,hx,h⟩|h
  · refine ⟨X,hx,?_⟩
    have he : I.card*P.card ≤ 4*g^4*C^2*(4*I.card+onTrace I T V X) := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos h₀ 2)
      linarith only [h,Nat.mul_le_mul_left (g^4*(4*I.card+onTrace I T V X))
        (Nat.pow_le_pow_left hk 2)]
    linarith only [he,Nat.mul_le_mul_left I.card h₁.le]
  have he := Progressions.energy_decay cfg.gen h₂
  exfalso
  linarith only [h,Nat.mul_le_mul_left (B^4*g^10*additive P) (Nat.pow_le_pow_left hk 5),
    Nat.mul_lt_mul_of_pos_right he (pow_pos h₀ 5)]

theorem joint_stabbing (hm : I.card*P.card ≤ g*mass I V) (hr : P.card ≤ B*I.card)
    (hs : Stabbing I T P h) (hz : Uses I T V Z)
    (hh : 0<h) (hg : 0<g) (hd : 0<C) (hk : Z.card ≤ C*P.card)
    (hn : linearLimit B (2*g) (64*B^2*g^2*C^3*h^2) < P.card) :
    ∃ X, Full P X ∧ I.card*P.card ≤
      2^19*B^4*g^8*C^6*h^4*onTrace I T V X := by
  have h₀ := (Nat.zero_le _).trans_lt hn
  obtain ⟨U,hu,ht,he,hk'⟩ := cfg.compact hs hz hm hh hg hk (Nat.le_mul_of_pos_left _ hd)
    hr (Nat.pos_of_mul_pos_right (h₀.trans_le hr))
  have hl : (observations I T U).card ≤ (64*B^2*g^2*C^3*h^2)*P.card := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos h₀ 2)
    exact hk'.trans_eq (by ring)
  obtain ⟨X,hx,hl'⟩ := hu.joint_linear he hr hl hn
  refine ⟨X,hx,hl'.trans ?_⟩
  exact (Nat.mul_le_mul_left _ (onTrace_mono I T X ht)).trans_eq (by ring)

end Sample

end Observers

end Directions
