module

public import Directions.NearMinimum.CompleteObsStage

/-!
# Linear bound for all directions determined by the supporting conic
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

def coef (Q D : ℕ) := 1176*Q*D^3

theorem cross_double (hf : Standard f) (hx : ∀ x ∈ X, f x) (ha : A ⊆ X) (hn : A.Nonempty) :
    (codes X).card*A.card ≤ ((crossCodes A X).card+A.card)^2 := by
  rcases hf with rfl|rfl|rfl
  · exact (Duo.circle hx).double ha (Subset.refl _) hn
  · exact (Duo.para hx).double ha (Subset.refl _) hn
  exact (Duo.hyper hx).double ha (Subset.refl _) hn

theorem roots_on : roots (contained I T X) T ⊆ X := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hi).2 (by simp [Tri.pts])

namespace Stage
variable (a₀ : Stage P X I T D Q)
include a₀

theorem chords (hn : 6 ≤ P.card) (hd : 0<D) : (codes X).card ≤ coef Q D*P.card := by
  let J := contained I T X
  let A := roots J T
  have hj : J ⊆ I := filter_subset ..
  have ha : A ⊆ X := roots_on
  have ht : J.card ≤ A.card*(6*D) := a₀.cfg.root_bound hn a₀.colors_le hj
  have h₁ : P.card ≤ Q*(A.card*(6*D)) := a₀.many.trans (Nat.mul_le_mul_left _ ht)
  have h₂ : 0<P.card := by omega
  have h₃ : A.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_right
    (Nat.pos_of_mul_pos_left (h₂.trans_le h₁)))
  obtain ⟨f,hf,hx,_⟩ := a₀.standard
  have hc := cross_double hf hx ha h₃
  have hl : (crossCodes A X).card ≤ (colors P I T).card + 2*J.card := by
    apply le_trans _ (cross_size hj)
    apply card_le_card
    intro z hz
    obtain ⟨x,hx,y,hy,h,rfl⟩ := mem_cross.mp hz
    exact mem_cross.mpr ⟨_,hx,_,a₀.sub hy,h,rfl⟩
  have hb : A.card ≤ P.card := card_le_card (ha.trans a₀.sub)
  have h₄ : (crossCodes A X).card+A.card ≤ 14*D*P.card := by
    linarith only [hl,a₀.colors_le,ht,Nat.mul_le_mul_right D hb,hb,
      Nat.le_mul_of_pos_left P.card hd]
  apply Nat.le_of_mul_le_mul_right _ h₂
  unfold coef
  linarith only [Nat.mul_le_mul_left (codes X).card h₁,
    Nat.mul_le_mul_left (Q*D) (hc.trans (Nat.pow_le_pow_left h₄ 2))]

end Stage

end CompleteViews

end Directions
