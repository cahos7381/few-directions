module

public import Directions.NearMinimum.CompleteObsAnchor

/-!
# A rich conic and many complete rows in standard coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound Third
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}

structure Stage (P X : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri) (D Q : ℕ) : Prop where
  cfg : Config P I T
  colors_le : (colors P I T).card ≤ D*P.card
  size_le : P.card ≤ Q*X.card
  many : P.card ≤ Q*(contained I T X).card
  sub : X ⊆ P
  standard : ∃ f, Standard f ∧ (∀ x ∈ X, f x) ∧ (∀ x ∈ P \ X, ¬f x)

def ratio (d D : ℕ) := 256*d*D^2

theorem through_rows (I : Finset ℕ) (T : ℕ → Tri) (P X : Finset ℂ) :
    onTrace I T (available P T) X ≤ (contained I T X).card*P.card :=
  sum_le_card_nsmul _ _ _ (fun i _ => card_le_card (inter_subset_left.trans
    (show available P T i ⊆ P from sdiff_subset)))

namespace Config
variable (cfg : Config P I T)
include cfg

theorem seed (hd : 0<d) (hr : P.card ≤ 2*d*I.card) (hk : (colors P I T).card ≤ D*P.card)
    (hn : max 5 (linearLimit (2*d) 2 D) < P.card) :
    ∃ S ⊆ P, OnConic S ∧ P.card ≤ ratio d D*S.card ∧
      P.card ≤ ratio d D*(contained I T S).card := by
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  have h₀ : 0<P.card := by omega
  have hi := Nat.pos_of_mul_pos_left (h₀.trans_le hr)
  obtain ⟨hg,hm⟩ := all_observers cfg.gen cfg.proper cfg.unique h₁
  rw [←size] at hk
  obtain ⟨S,hs,he,ht⟩ := direction_joint_observations hg hm hr hk h₂
  refine ⟨S,hs,he,?_,?_⟩
  · have hl : P.card ≤ 128*D^2*S.card := by
      apply Nat.le_of_mul_le_mul_left _ hi
      exact (ht.trans (Nat.mul_le_mul_left _ (onTrace_bound ..))).trans_eq (by ring)
    unfold ratio
    exact hl.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  unfold ratio
  apply Nat.le_of_mul_le_mul_right _ h₀
  have hl := ht.trans (Nat.mul_le_mul_left _ (through_rows ..))
  linarith only [Nat.mul_le_mul_left (2*d) hl,Nat.mul_le_mul_right P.card hr]

theorem stage (hd : 0<d) (hr : P.card ≤ 2*d*I.card) (hk : (colors P I T).card ≤ D*P.card)
    (hn : max 5 (linearLimit (2*d) 2 D) < P.card) (hv : 5*ratio d D ≤ P.card) :
    ∃ (F : PlaneMap) (X : Finset ℂ), Stage (P.image F) X I (transform F T) D (ratio d D) := by
  obtain ⟨S,hs,he,hl,hu⟩ := cfg.seed hd hr hk hn
  have h₀ := Nat.pos_of_mul_pos_right ((Nat.zero_le _ |>.trans_lt hn).trans_le hl)
  have h₁ : 5 ≤ S.card := Nat.le_of_mul_le_mul_left (by rw [mul_comm (ratio d D) 5]; exact hv.trans hl) h₀
  obtain ⟨F,f,X,hf,hx,ha,hc,ho⟩ := standard_core (cfg.gen.mono hs) hs he h₁
  refine ⟨F,X,cfg.move F,?_,?_,?_,hx,f,hf,hc,ho⟩
  · rwa [color_move,card_image_of_injective _ F.injective]
  · have hh := card_le_card ha
    rw [card_image_of_injective _ F.injective] at hh ⊢
    exact hl.trans (Nat.mul_le_mul_left _ hh)
  rw [card_image_of_injective _ F.injective]
  apply hu.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨hi,ht⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,by rw [transform,Tri.move_pts];exact (image_mono _ ht).trans ha⟩

end Config

end CompleteViews

end Directions
