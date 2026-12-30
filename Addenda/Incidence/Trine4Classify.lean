module

public import Addenda.Incidence.Trine4Blossom

/-!
# Complete classification of quadrangles for a free triple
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

def quadratic (h : ℕ) (Y X : Finset ℂ) :=
  ∃ α β γ q, Ordered h Y α β γ ∧ q ∈ roots h ∧ q^2*(-productOf Y)=1 ∧
    X = rotate q (seed α β γ)

def linear (h : ℕ) (Y X : Finset ℂ) :=
  3 ∣ h ∧ ∃ α ∈ Y, ∃ q ∈ roots h, q^2*α=1 ∧ X = rotate q (flower Y α)

theorem classify (Q : TripleSet h Y) (hh : 40 < h) (hx : X ∈ tests (roots h) (key Y)) :
    quadratic h Y X ∨ linear h Y X := by
  obtain ⟨u,hu,he⟩ := spread Q.pos Q.ev Q.unit Q.outside
  have hp : code u ∉ roots h := by rw [he];exact Q.outside
  have ht : (1:ℂ) ∈ available h u := by
    rw [available,he,Q.clear,sdiff_empty]
    exact one_mem_roots Q.pos
  have a := general hh Q.ev hu hp ht
  have hk := (tangent Q.pos Q.ev hu hp (one_mem_roots Q.pos)).1.trans he
  have hm : 5 ≤ (roots h).card := by rw [card_roots Q.pos];omega
  have hr : X ∈ remainder (roots h) (point u 1) := by
    rw [test_eq (as_pair a) hm (Subset.refl _),hk]
    exact hx
  have hv := regular (as_pair a) hm hr a.pos a.even (Subset.refl _) (by rw [hk];exact Q.outside)
  rw [hk] at hv
  obtain ⟨E,J,C,ρ,G⟩ := obtain_layout Q (mem_tests.mp hx).1 hv
  rcases G.degree with rfl|rfl
  · exact Or.inr (linear_shape Q hx G)
  exact Or.inl (quadratic_shape Q hx G)

theorem sum_rot (hq : q ≠ 0) (Z : Finset ℂ) : ∑ x ∈ rotate q Z, x = q*∑ x ∈ Z, x := by
  rw [rotate,sum_image (show Set.InjOn (q*·) ↑Z from fun _ _ _ _ h => mul_left_cancel₀ hq h),←mul_sum]

theorem not_split (hh : 0 < h) (hv : Even h) (hp : p ∉ roots h) (hs : X ⊆ roots h)
    (hn : ∑ x ∈ X, x ≠ 0) : ¬splitQuad X p := by
  rintro (ha|⟨a,b,c,d,hX,hab,_⟩)
  · have he : X.image Neg.neg = X := eq_of_subset_of_card_le (image_subset_iff.mpr ha)
      (by rw [card_image_of_injective _ neg_injective])
    have hz : ∑ x ∈ X, x = -(∑ x ∈ X, x) := by
      conv_lhs => rw [←he,sum_image neg_injective.injOn,sum_neg_distrib]
    exact hn (neg_eq_self.mp hz.symm)
  have h₁ := hs (show a ∈ X by rw [hX];simp)
  have h₂ := hs (show b ∈ X by rw [hX];simp)
  have hc := Moving.neg_root hh hv (mul_mem_roots hh h₁ h₂)
  rw [hab,neg_neg] at hc
  exact hp hc


theorem seed_sum (O : Ordered h Y α β γ) :
    ∑ z ∈ seed α β γ, z = (β-γ)*(∑ z ∈ Y, z) := by
  obtain ⟨_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := units_four
    (show Phase.UnitSet (seed α β γ) from fun _ h => roots_unit O.pos (O.basis h))
    O.four (show seed α β γ={α*β,β*β,-(α*γ),-(γ*γ)} from rfl)
  simp only [seed,sum_insert (by simp [h₁,h₂,h₃] : α*β ∉ ({β*β,-(α*γ),-(γ*γ)} : Finset ℂ)),
    sum_insert (by simp [h₄,h₅] : β*β ∉ ({-(α*γ),-(γ*γ)} : Finset ℂ)),
    sum_insert (by simpa using h₆ : -(α*γ) ∉ ({-(γ*γ)} : Finset ℂ)),sum_singleton]
  rw [O.list]
  simp [O.xy,O.xz,O.yz]
  ring

theorem order_first (Q : TripleSet h Y) (ha : α ∈ Y) : ∃ β γ, Ordered h Y α β γ := by
  obtain ⟨β,γ,hn,he⟩ := card_eq_two.mp (show (Y.erase α).card=2 by rw [card_erase_of_mem ha,Q.clean.size])
  obtain ⟨hb,hb'⟩ := mem_erase.mp (show β ∈ Y.erase α by rw [he];simp)
  obtain ⟨hc,hc'⟩ := mem_erase.mp (show γ ∈ Y.erase α by rw [he];simp)
  exact ⟨β,γ,Q,ha,hb',hc',hb.symm,hc.symm,hn⟩

theorem submit (Q : TripleSet h Y) (hq : q ∈ roots h) (hr : q^2*r=1)
    (hs : Z ⊆ roots h) (hc : Z.card=4) (hn : ∑ x ∈ Z, x ≠ 0)
    (he : moment Z (r*key Y) (productOf Z)=0) :
    rotate q Z ∈ tests (roots h) (key Y) := by
  have hv := unit_ne (roots_unit Q.pos hq)
  have ha : rotate q Z ⊆ roots h := image_subset_iff.mpr fun _ h => mul_mem_roots Q.pos hq (hs h)
  have hf := rot_moment hv hc (r*key Y)
  rw [he,mul_zero,←mul_assoc,hr,one_mul] at hf
  exact mem_tests.mpr ⟨ha,(rot_n hv _).trans hc,hf,
    not_split Q.pos Q.ev Q.outside ha (by rw [sum_rot hv];exact mul_ne_zero hv hn)⟩

theorem iff (Q : TripleSet h Y) (hh : 40 < h) :
    X ∈ tests (roots h) (key Y) ↔ quadratic h Y X ∨ linear h Y X := by
  refine ⟨classify Q hh,?_⟩
  rintro (⟨α,β,γ,q,O,hq,hr,rfl⟩|⟨hd,α,ha,q,hq,hr,rfl⟩)
  · exact submit Q hq hr O.basis O.four (by rw [seed_sum O];exact mul_ne_zero (sub_ne_zero.mpr O.yz) Q.reference.ne) O.equation
  obtain ⟨β,γ,O⟩ := order_first Q ha
  exact submit Q hq hr (Blossom.basis O hd) (Blossom.four O)
    (by rw [Blossom.sum_eq O];exact Q.reference.ne) (Blossom.equation O hd)

end Four

end Trine

end Trace

end Directions
