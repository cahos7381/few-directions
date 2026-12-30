module

public import Addenda.Incidence.Trine4Scale

/-!
# In degree one a single variable has a pair of coefficients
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
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' l : ℂ} {J : ℤ} {E : ℂ → ℂ → ℤ} {Z : Finset ℂ} {C : ℂ → ℂ} {ρ : ℂ} {α β γ δ : ℂ}

structure Split (h : ℕ) (X Y : Finset ℂ) (E : ℂ → ℂ → ℤ) (α β γ x y z w : ℂ) : Prop where
  q : Quad X x y z w
  o : Ordered h Y α β γ
  ex : E x α=1
  ey : E y α=1
  ez : E z β=1
  ew : E w γ=1

namespace Layout
variable (g : Layout X Y E 1 C ρ)
include g

theorem linear_row (hx : x ∈ X) : ∃ t ∈ Y, E x t=1 := by
  obtain ⟨t,ht,he⟩ := g.active hx
  have := (single_le_sum (g.nn _ hx) ht).trans_eq (g.rows _ hx)
  exact ⟨t,ht,by omega⟩

theorem twice : ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ∃ t ∈ Y, E x t=1 ∧ E y t=1 := by
  choose! s hs he using fun x (hx : x ∈ X) => g.linear_row hx
  by_contra! hn
  have hi : Set.InjOn s ↑X := by
    intro x hx y hy h
    by_contra hh
    exact hn x hx y hy hh (s x) (hs _ hx) (he _ hx) (by rw [h,he _ hy])
  have hb := card_le_card_of_injOn s (fun _ h => hs _ h) hi
  rw [g.four,g.three] at hb
  omega

theorem linear (Q : TripleSet h Y) :
    ∃ α β γ x y z w, Split h X Y E α β γ x y z w := by
  obtain ⟨x,hx,y,hy,hxy,α,ha,ex,ey⟩ := g.twice
  have hs : ({x,y}:Finset ℂ) ⊆ X := insert_subset hx (singleton_subset_iff.mpr hy)
  obtain ⟨z,w,hzw,hw⟩ := card_eq_two.mp (show (X \ {x,y}).card=2 by
    rw [card_sdiff_of_subset hs,g.four,card_pair hxy])
  have hz := mem_sdiff.mp (show z ∈ X \ {x,y} by rw [hw];simp)
  have hw' := mem_sdiff.mp (show w ∈ X \ {x,y} by rw [hw];simp)
  simp only [mem_insert,mem_singleton,not_or] at hz hw'
  obtain ⟨β,hb,ez⟩ := g.linear_row hz.1
  obtain ⟨γ,hc,ew⟩ := g.linear_row hw'.1
  have ha' (v) (hv : v ∈ X) (h₁ : v ≠ x) (h₂ : v ≠ y) : E v α=0 :=
    g.third_zero hx hy hxy ha (by omega) (by omega) hv h₁ h₂
  have hz₀ := ha' z hz.1 hz.2.1 hz.2.2
  have hw₀ := ha' w hw'.1 hw'.2.1 hw'.2.2
  have hab : α ≠ β := by rintro rfl;omega
  have hac : α ≠ γ := by rintro rfl;omega
  have hbc : β ≠ γ := by
    rintro rfl
    have he := g.separated hx hy hxy ha ex ey hb hab.symm
    rw [g.pair hz.1 hw'.1 hzw hb (by omega) (by omega),card_pair hzw] at he
    omega
  exact ⟨α,β,γ,x,y,z,w,quad g.four hx hy hz.1 hw'.1 hxy (Ne.symm hz.2.1)
    (Ne.symm hw'.2.1) (Ne.symm hz.2.2) (Ne.symm hw'.2.2) hzw,⟨Q,ha,hb,hc,hab,hac,hbc⟩,ex,ey,ez,ew⟩

end Layout

end Four

end Trine

end Trace

end Directions
