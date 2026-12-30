/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankTruncate

/-!
# When inversions form cliques, every inverted rank difference is negated
-/

@[expose] public section
open Finset Function
open scoped Classical

namespace Directions.BandGap.Lift.Rank

variable {I : Type*} {p q : I → ℤ} {x y z : I}

def Flip (p q : I → ℤ) (x y : I) : Prop :=
  (p x < p y ∧ q y < q x) ∨ (p y < p x ∧ q x < q y)

def Cliques (p q : I → ℤ) : Prop :=
  ∀ x y z, Flip p q x y → Flip p q y z → x ≠ z → Flip p q x z

theorem Flip.symm (h : Flip p q x y) : Flip p q y x := Or.symm h

theorem Flip.reverse (h : Flip p q x y) : Flip q p x y := by
  unfold Flip at *
  omega

theorem Flip.ne (h : Flip p q x y) : x ≠ y := by
  rintro rfl
  simp [Flip] at h

theorem Cliques.reverse (h : Cliques p q) : Cliques q p :=
  fun x y z h₁ h₂ he => (h x y z h₁.reverse h₂.reverse he).reverse

theorem Cliques.between (h : Cliques p q) (hq : Injective q)
    (hp₁ : p x < p z) (hp₂ : p z < p y) (hq' : q y < q x) :
    q y < q z ∧ q z < q x := by
  have hne₁ : x ≠ z := ne_of_apply_ne p hp₁.ne
  have hne₂ : y ≠ z := ne_of_apply_ne p hp₂.ne'
  have hf : Flip p q x y := Or.inl ⟨hp₁.trans hp₂,hq'⟩
  have hx := hq.ne hne₁
  rcases lt_or_gt_of_ne hx with he|he
  · have hl := h x y z hf (Or.inr ⟨hp₂,hq'.trans he⟩) hne₁
    unfold Flip at hl
    omega
  have hr := h y x z hf.symm (Or.inl ⟨hp₁,he⟩) hne₂
  unfold Flip at hr
  omega

theorem Cliques.length_le (h : Cliques p q) (hp : Surjective p) (hq : Injective q)
    (hp' : p x < p y) (hq' : q y < q x) : p y - p x ≤ q x - q y := by
  have he := rightInverse_surjInv hp
  have hc : (Ioo (p x) (p y)).card ≤ (Ioo (q y) (q x)).card := by
    apply card_le_card_of_injOn (q ∘ surjInv hp) _ (hq.comp he.injective).injOn
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hi
    exact mem_Ioo.mpr (h.between hq (by rw [he]; exact h₁) (by rw [he]; exact h₂) hq')
  rw [Int.card_Ioo,Int.card_Ioo] at hc
  omega

theorem Cliques.distance (h : Cliques p q) (hp : Bijective p) (hq : Bijective q)
    (hf : Flip p q x y) : p x - p y = -(q x - q y) := by
  rcases hf with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have ha := h.length_le hp.2 hq.1 h₁ h₂
    have hb := h.reverse.length_le hq.2 hp.1 h₂ h₁
    omega
  have ha := h.length_le hp.2 hq.1 h₁ h₂
  have hb := h.reverse.length_le hq.2 hp.1 h₂ h₁
  omega

end Directions.BandGap.Lift.Rank
