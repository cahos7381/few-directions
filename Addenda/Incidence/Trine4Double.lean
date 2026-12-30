module

public import Addenda.Incidence.Trine4Six

/-!
# Two linear terms per square vertex when three divides the order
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

def squares (h : ℕ) (Y : Finset ℂ) := Y.filter fun a => ∃ t ∈ roots h, t^2=a

def scales (h : ℕ) (Y : Finset ℂ) := (roots h).filter fun t => t^2 ∈ Y

def sprout (Y : Finset ℂ) (t : ℂ) := rotate t⁻¹ (flower Y (t^2))

theorem scale_size (Q : TripleSet h Y) :
    (scales h Y).card = 2*(squares h Y).card := by
  have hs : Set.MapsTo (fun t : ℂ => t^2) ↑(scales h Y) ↑(squares h Y) := by
    intro t ht
    obtain ⟨ht,hx⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hx,t,ht,rfl⟩
  have he (a) (ha : a ∈ squares h Y) :
      ((scales h Y).filter fun t => t^2=a).card=2 := by
    obtain ⟨ha,t,ht,rfl⟩ := mem_filter.mp ha
    have hf : ((scales h Y).filter fun i => i^2=t^2) = {t,-t} := by
      ext i
      rw [mem_insert,mem_singleton]
      constructor
      · exact fun hi => sq_eq_sq_iff_eq_or_eq_neg.mp (mem_filter.mp hi).2
      rintro (rfl|rfl)
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,ha⟩,rfl⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨Moving.neg_root Q.pos Q.ev ht,by rwa [neg_sq]⟩,neg_sq _⟩
    rw [hf,card_pair (fun he => unit_ne (roots_unit Q.pos ht) (neg_eq_self.mp he.symm))]
  rw [card_eq_sum_card_fiberwise hs,sum_congr rfl he,sum_const,smul_eq_mul,mul_comm]

theorem linear_size (Q : TripleSet h Y) (hh : 40<h) (hd : 3 ∣ h) :
    (typeOne h Y).card=2*(squares h Y).card := by
  have hi : Set.InjOn (sprout Y) ↑(scales h Y) := by
    intro t ht u hu he
    obtain ⟨ht,hx⟩ := mem_filter.mp ht
    obtain ⟨hu,hy⟩ := mem_filter.mp hu
    have ha := linear_sum Q hx (inv_mem_roots Q.pos ht)
    change rotate t⁻¹ (flower Y (t^2)) = rotate u⁻¹ (flower Y (u^2)) at he
    rw [he,linear_sum Q hy (inv_mem_roots Q.pos hu)] at ha
    exact inv_injective (mul_right_cancel₀ Q.reference.ne ha.symm)
  have hs : typeOne h Y = (scales h Y).image (sprout Y) := by
    ext X
    constructor
    · intro hx
      obtain ⟨_,_,α,ha,q,hq,hr,rfl⟩ := mem_filter.mp hx
      have he : (q⁻¹)^2=α := by rw [inv_pow];exact inv_eq_of_mul_eq_one_right hr
      exact mem_image.mpr ⟨q⁻¹,mem_filter.mpr ⟨inv_mem_roots Q.pos hq,he.symm ▸ ha⟩,
        by rw [sprout,inv_inv,he]⟩
    intro hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨ht,ha⟩ := mem_filter.mp ht
    have hn := unit_ne (roots_unit Q.pos ht)
    have hv : linear h Y (sprout Y t) :=
      ⟨hd,t^2,ha,t⁻¹,inv_mem_roots Q.pos ht,by rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hn)],rfl⟩
    exact mem_filter.mpr ⟨(iff Q hh).mpr (Or.inr hv),hv⟩
  rw [hs,card_image_of_injOn hi,scale_size Q]

theorem linear_count (Q : TripleSet h Y) (hh : 40<h) :
    (typeOne h Y).card = if 3 ∣ h then 2*(squares h Y).card else 0 := by
  split
  next h => exact linear_size Q hh h
  next hn =>
    exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun _ hx => hn (mem_filter.mp hx).2.1)

end Four

end Trine

end Trace

end Directions
