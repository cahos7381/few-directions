module

public import Addenda.Angles.Ten28Five

/-!
# Passing from the ordinate bound to the product coordinates
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.Ten28

variable {h : ℕ} {S : Finset (ℂ × ℂ)} {d e f D : ℂ}
variable {z w : ℂ} {σ : ℂ ≃+* ℂ}
variable {a b c r t u v : ℂ}
variable {x y k : ℂ} {Y : Finset ℂ}


theorem normalized (hx : x ≠ 0) (hy : y ≠ 0) (hD : D ≠ 0)
    (he : ((-1)*x^2+2*x+(-1))*(d*y^2+e*y+f) = D*x*y) :
    (2-tr x)*slot (d/D) (e/D) (f/D) y = 1 := by
  unfold slot tr
  field_simp
  linear_combination he

theorem multiplicity (hn : ∀ p ∈ S, p.1 ≠ 0)
    (he : ∀ p ∈ S, (2-tr p.1)*slot a b c p.2 = 1) :
    S.card ≤ 2 * (S.image Prod.snd).card := by
  apply Finset.card_le_mul_card_image
  intro y hy
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  apply le_trans _ (card_le_two (a := q) (b := (q.1⁻¹,q.2)))
  apply card_le_card
  intro p hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  have hv := read_eq (he p hp)
  rw [h,read_eq (he q hq)] at hv
  simp only [mem_insert,mem_singleton]
  rcases tr_eq (hn p hp) (hn q hq) hv.symm with h'|h'
  · exact .inl (Prod.ext h' h)
  exact .inr (Prod.ext h' h)

theorem ten (ho : Odd h) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1^h = 1) (hy : ∀ p ∈ S, p.2^h = 1)
    (hPQ : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 10 := by
  have hn (p) (hp : p ∈ S) := root_ne ho (hx p hp)
  have he (p) (hp : p ∈ S) := normalized (hn p hp) (root_ne ho (hy p hp)) hD (hPQ p hp)
  have s : Sample (S.image Prod.snd) h (d/D) (e/D) (f/D) := by
    refine ⟨ho,div_ne_zero hd hD,div_ne_zero hf hD,?_,?_⟩
    · intro y h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact hy p hp
    intro y h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact ⟨p.1,hx p hp,he p hp⟩
  exact (multiplicity hn he).trans (Nat.mul_le_mul_left 2 s.five)

end Directions.Ten28
