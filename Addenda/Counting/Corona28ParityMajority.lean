module

public import Addenda.Counting.Corona28ParityInduction

/-!
# Character majority for a critical square

Let A lie in a finite circular group and |AA| < 2|A|. Every character
of order at most two takes the value +1 on strictly more than half the
products, unless the period of AA itself contains a negative element.
The proof uses the existing two-atom interval theorem and Kneser.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona.Parity

open Phase Signed TwoAtom Turn.Petals

variable {U H A B S T : Finset ℂˣ} {χ ψ : ℂˣ → ℂ} {f : ℂˣ →* ℂˣ} {u v x y : ℂˣ}

theorem normalized_majority (hu : IsFiniteSubgroup U) (ha : A⊆U) (h₁ : 1∈A)
    (hm : (A*A).card<2*A.card) (ho : Odd (A*A).card)
    (hc : Tone U χ) : Majority χ (A*A) := by
  suffices hall : ∀ n:ℕ, ∀ {V E : Finset ℂˣ} {ξ : ℂˣ→ℂ}, V.card=n →
      IsFiniteSubgroup V → E⊆V → 1∈E → (E*E).card<2*E.card → Odd (E*E).card →
      Tone V ξ → Majority ξ (E*E) from hall _ rfl hu ha h₁ hm ho hc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V E ξ hn hv he he' hm' ho' hc'
    have hp : Smaller V :=
      fun {_ _ _} h => ih _ (h.trans_eq hn) rfl
    by_cases hq : (E*E).card+1=2*E.card
    · by_cases hg : Expands V E
      · exact small_base hv he he' hm' ho' hc' hg
      obtain ⟨H,hh,hh'⟩ := hyper_of_not_expands hg
      exact hp.hyper hv he he' hc' hq ho' hh hh'
    exact hp.subcritical hv he he' hc' hm' ho' hq

theorem odd_majority (hu : IsFiniteSubgroup U) (ha : A⊆U)
    (hm : (A*A).card<2*A.card) (ho : Odd (A*A).card) (hc : Tone U χ) :
    Majority χ (A*A) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by omega)
  have hi := hu.inv_mem (ha hx)
  have hs : translate x⁻¹ A ⊆ U :=
    (translate_subset_mul hi).trans (prod_sub hu Subset.rfl ha)
  have h₁ : 1∈translate x⁻¹ A := by simpa using mem_translate (x:=x⁻¹) hx
  have he : translate x⁻¹ A * translate x⁻¹ A = translate (x⁻¹*x⁻¹) (A*A) := by
    rw [←translate_mul,mul_translate,translate_trans]
  have hh := normalized_majority hu hs h₁
    (by rwa [he,card_translate,card_translate]) (by rwa [he,card_translate]) hc
  rw [he] at hh
  exact (hc.shifted hu hi (prod_sub hu ha ha)).mp hh

theorem majority_or_flip (hu : IsFiniteSubgroup U) (ha : A⊆U)
    (hm : (A*A).card<2*A.card) (hc : Tone U χ) :
    Majority χ (A*A) ∨ ∃ x∈U, χ x= -1 ∧ ∀ y∈A*A, x*y∈A*A := by
  have hn : A.Nonempty := card_pos.mp (by omega)
  let H := (A*A).mulStabilizer
  have o : Completion A H (A*H) := ⟨hn,rfl,rfl,by omega⟩
  have hs : H⊆U := by
    intro x hx
    obtain ⟨y,hy⟩ := hn.mul hn
    have hz := mul_mem_mul hy hx
    rw [o.stable] at hz
    have ht := hu.mul_mem (hu.inv_mem (prod_sub hu ha ha hy)) (prod_sub hu ha ha hz)
    simpa using ht
  by_cases ht : ∀ x∈H, χ x=1
  · left
    let f : ℂˣ →* ℂˣ := powMonoidHom H.card
    have hf : QuotientBy H f := Phase.quotient o.group
    obtain ⟨ψ,hψ,he⟩ := hc.descend hu hs hf ht
    have he' : (A.image f*A.image f).card+1=2*(A.image f).card := by
      apply Nat.eq_of_mul_eq_mul_right o.positive
      rw [Nat.add_mul,one_mul,←image_mul,←hf.size,o.stable,Nat.mul_assoc,←hf.size,o.balance]
    have ho : Odd (A.image f*A.image f).card :=
      ⟨(A.image f*A.image f).card/2,by omega⟩
    apply lift_majority hu hs hf he (prod_sub hu ha ha) (by rw [o.stable];have := o.positive;omega)
    rw [image_mul]
    exact odd_majority (QuotientBy.image_group f hu) (image_mono _ ha) (by omega) ho hψ
  push Not at ht
  obtain ⟨x,hx,hx'⟩ := ht
  right
  refine ⟨x,hs hx,hc.negative (hs hx) hx',?_⟩
  intro y hy
  have hz := mul_mem_mul hy hx
  rw [o.stable] at hz
  rwa [mul_comm x y]

end Directions.Corona.Parity
