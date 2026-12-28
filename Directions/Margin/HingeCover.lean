module

public import Directions.Margin.HingeCoefficients

/-!
# Uniform covering of torsion pairs by monomial level sets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Biquad

open scoped Classical Pointwise
variable {a b c d e f D k : ℂ} {i j h : ℕ} {S : Finset (ℂ × ℂ)}

def visible : Finset Index := univ.erase (0,0)

theorem card_visible : visible.card = 8 := by
  rw [visible,card_erase_of_mem (mem_univ _),card_univ]
  simp [Index]

theorem visible_sum {t : Index} (ht : t ∈ visible) : 0 < t.1.val + t.2.val := by
  have hn := (mem_erase.mp ht).1
  by_contra! he
  apply hn
  exact Prod.ext (Fin.ext (by simpa using (show t.1.val = 0 by omega)))
    (Fin.ext (by simpa using (show t.2.val = 0 by omega)))

theorem relation_cover (hh : 0 < h)
    (hc : c ≠ 0) (hf : f ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ roots h) (hy : ∀ p ∈ S, p.2 ∈ roots h)
    (hPQ : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    ∃ U : Finset ℂ, U.card ≤ Mann.capacity 9 ∧
      ∀ p ∈ S, ∃ t ∈ visible, (monomial p t)⁻¹ ∈ U := by
  have hz : ∀ p ∈ S, (∑ t, coeff a b c d e f D t * monomial p t) = 0 := by
    rintro ⟨x,y⟩ hp
    exact (coeff_sum x y).trans (sub_eq_zero.mpr (hPQ (x,y) hp))
  obtain ⟨U,hU,hs⟩ := jamison_quotient_cover hh
    (fun p hp => monomial_mem hh (hx p hp) (hy p hp)) hz (coeff_origin hc hf)
  refine ⟨U,?_,?_⟩
  · rw [show Fintype.card Index = 9 by simp [Index]] at hU
    exact hU
  intro p hp
  obtain ⟨t,ht,he⟩ := hs p hp
  refine ⟨t,mem_erase.mpr ⟨ht,mem_univ t⟩,?_⟩
  rwa [show monomial p (0,0) = 1 by simp [monomial],one_div] at he

theorem bound_by_cover {α β γ : Type*} [DecidableEq α] [DecidableEq γ]
    {A : Finset α} {T : Finset β} {U : Finset γ} {m : ℕ} {F : α → β → γ}
    (h : ∀ p ∈ A, ∃ t ∈ T, F p t ∈ U)
    (hk : ∀ t ∈ T, ∀ k ∈ U, (A.filter fun p => F p t = k).card ≤ m) :
    A.card ≤ T.card * U.card * m := by
  let G (v : β × γ) := A.filter (fun p => F p v.1 = v.2)
  have hs : A ⊆ (T ×ˢ U).biUnion G := by
    intro p hp
    obtain ⟨t,ht,hu⟩ := h p hp
    exact mem_biUnion.mpr ⟨(t,F p t),mem_product.mpr ⟨ht,hu⟩,mem_filter.mpr ⟨hp,rfl⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _v ∈ T ×ˢ U, m :=
      sum_le_sum (fun v hv => hk _ (mem_product.mp hv).1 _ (mem_product.mp hv).2)
    _ = _ := by simp [card_product]

end Biquad

end Directions
