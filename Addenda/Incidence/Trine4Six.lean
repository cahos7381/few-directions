module

public import Addenda.Incidence.Trine4Separate

/-!
# Exact size of the quadratic family
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine
namespace Four

open Atoms Frequency Tangencies Generic Triple
variable {P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' l : ℂ} {J : ℤ} {E : ℂ → ℂ → ℤ} {Z : Finset ℂ} {C : ℂ → ℂ} {ρ : ℂ} {α β γ δ : ℂ}

def typeTwo (h : ℕ) (Y : Finset ℂ) := (tests (roots h) (key Y)).filter (quadratic h Y)
def typeOne (h : ℕ) (Y : Finset ℂ) := (tests (roots h) (key Y)).filter (linear h Y)

theorem quadratic_size (Q : TripleSet h Y) (hh : 40<h) (hw : w ∈ roots h)
    (hs : w^2= -productOf Y) : (typeTwo h Y).card=6 := by
  have hn := unit_ne (roots_unit Q.pos hw)
  have hm := inv_mem_roots Q.pos hw
  have hr : (w⁻¹)^2*(-productOf Y)=1 := by rw [inv_pow,←hs,inv_mul_cancel₀ (pow_ne_zero _ hn)]
  have ho (s : ℂ × ℂ) (hs : s ∈ Y.offDiag) : ∃ x, Ordered h Y x s.1 s.2 :=
    Q.ordered hs
  choose! a ha using ho
  let f (s : ℂ × ℂ) := rotate w⁻¹ (seed (a s) s.1 s.2)
  have hi : Set.InjOn f ↑Y.offDiag := by
    intro u hu v hv he
    have he' := Function.LeftInverse.injective (rot_inv (inv_ne_zero hn)) he
    change seed (a u) u.1 u.2 = seed (a v) v.1 v.2 at he'
    apply Prod.ext
    · apply (ha v hv).tag (ha u hu).second
      rw [←he']
      simp [seed]
    apply (ha v hv).dual (ha u hu).third
    rw [←he']
    simp [seed]
  have hg (α β γ) (O : Ordered h Y α β γ) :
      rotate w⁻¹ (seed α β γ) ∈ Y.offDiag.image f := by
    have ht : (β,γ) ∈ Y.offDiag := mem_offDiag.mpr ⟨O.second,O.third,O.yz⟩
    have h₁ : Ordered h Y (a (β,γ)) β γ := ha _ ht
    have h₂ := h₁.first
    rw [O.list] at h₂
    simp only [mem_insert,mem_singleton] at h₂
    have h₃ := h₂.resolve_right (not_or_intro h₁.xy h₁.xz)
    exact mem_image.mpr ⟨_,ht,by simp [f,h₃]⟩
  have he : typeTwo h Y = Y.offDiag.image f := by
    ext X
    constructor
    · intro hx
      obtain ⟨_,α,β,γ,q,O,hq,he,rfl⟩ := mem_filter.mp hx
      have ht := mul_right_cancel₀ (neg_ne_zero.mpr (unit_ne (roots_unit Q.pos Q.reference.base))) (he.trans hr.symm)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with rfl|h
      · exact hg α β γ O
      have hz : rotate q (seed α β γ) = rotate w⁻¹ (seed α γ β) := by
        ext i
        simp [h,rotate,seed]
        tauto
      rw [hz]
      exact hg α γ β O.swap
    intro hx
    obtain ⟨s,ht,rfl⟩ := mem_image.mp hx
    have hz : quadratic h Y (f s) := ⟨_,_,_,_,ha _ ht,hm,hr,rfl⟩
    exact mem_filter.mpr ⟨(iff Q hh).mpr (Or.inl hz),hz⟩
  rw [he,card_image_of_injOn hi,offDiag_card,Q.clean.size]

theorem quadratic_count (Q : TripleSet h Y) (hh : 40<h) :
    (typeTwo h Y).card = if Trine.square h Y then 6 else 0 := by
  split
  next hs =>
    obtain ⟨w,hw,he⟩ := hs
    exact quadratic_size Q hh hw he
  next hn =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro X hx
    obtain ⟨_,_,_,_,q,_,hq,hr,_⟩ := mem_filter.mp hx
    exact hn ⟨q⁻¹,inv_mem_roots Q.pos hq,by rw [inv_pow];exact inv_eq_of_mul_eq_one_right hr⟩

end Four

end Trine

end Trace

end Directions
