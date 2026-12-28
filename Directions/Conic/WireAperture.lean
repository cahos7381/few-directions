module

public import Directions.Conic.JamisonLinear

/-!
# Short intervals certify individual points on a long path
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

variable {R T L H W D B₁ : ℕ} {I : Finset ℕ} {a₀ a₁ : ℕ × ℂ}
namespace Local

def Accepts (P : Finset ℂ) (R t : ℕ) (p : ℂ) :=
  Edge P t p (next P t p) ∧ Certified P R p (next P t p)

def tally (P : Finset ℂ) (s r b R : ℕ) (p : ℂ) :=
  ∑ i∈range r, ((range b).filter fun j => Accepts P R (s+(i+j+97)) p).card

def slip (P : Finset ℂ) (s r b : ℕ) (p : ℂ) :=
  ((range r).filter fun i => ¬Secure P (s+i) (b+193) p).card

theorem mini (hP : Regular P) (h : Secure P (s+i) (b₀+193) p) :
    b₀ ≤ ((range b₀).filter fun j => Accepts P 0 (s+(i+j+97)) p).card+2890 := by
  obtain ⟨X,hx⟩ := hP.local_conic (h.1 0 (by omega))
  by_cases hb : 2890≤b₀
  · apply (certified_hits hP h (by omega : 0+2890≤b₀)).trans
    apply Nat.add_le_add_right
    apply card_le_card
    intro j hj
    obtain ⟨hj,hh⟩ := mem_filter.mp hj
    have hj' := mem_range.mp hj
    have he := (hP.routing h.1 hx (by omega : j+96<b₀+193+2)).2
    refine mem_filter.mpr ⟨hj,?_⟩
    rw [show s+(i+j+97)=s+i+(j+96)+1 by omega]
    exact ⟨he,hh⟩
  omega

theorem tally_weak (hP : Regular P) (s r b₀ : ℕ) (p : ℂ) :
    r*b₀ ≤ tally P s r b₀ 0 p + (r*2890+b₀*slip P s r b₀ p) := by
  have h (i) (_ : i∈range r) : b₀ ≤
      ((range b₀).filter fun j => Accepts P 0 (s+(i+j+97)) p).card+
      (2890+b₀*(if ¬Secure P (s+i) (b₀+193) p then 1 else 0)) := by
    split
    · simp;omega
    next hn => simpa using mini hP (not_not.mp hn)
  simpa only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,card_range,tally,slip,card_filter]
    using sum_le_sum h

end Local

end Wiring

end Directions
