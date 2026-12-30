module

public import Addenda.Incidence.Trine4Exact

/-!
# Square classes and the parity of a three-fold product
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

def offset (k m : ℕ) := (if Even (k + (3-m)) then 6 else 0) + if 3 ∣ k then 2*m else 0

theorem square_iff (hk : 0<k) (x : ℂ) :
    (∃ t ∈ roots (2*k), t^2=x) ↔ x ∈ roots k := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    rw [mem_roots hk,←pow_mul]
    exact (mem_roots (by omega)).mp ht
  exact fun hx => square_root hk ((mem_roots hk).mp hx)

theorem square_set (hk : 0<k) (Y : Finset ℂ) :
    squares (2*k) Y = Y ∩ roots k := by
  ext x
  rw [squares,mem_filter,mem_inter,square_iff hk]

theorem sign (hk : 0<k) (hs : Y ⊆ roots (2*k)) (hc : Y.card=3) :
    Trine.square (2*k) Y ↔ Even (k+(3-(Y ∩ roots k).card)) := by
  have hd := inter_subset_left (s₁:=Y) (s₂:=roots k)
  have ht : (∏ y ∈ Y, y^k) = (-1:ℂ)^(3-(Y ∩ roots k).card) := by
    have hp (y) (hy : y ∈ Y ∩ roots k) : y^k=1 := (mem_roots hk).mp (mem_inter.mp hy).2
    have hn (y) (hy : y ∈ Y \ (Y ∩ roots k)) : y^k = -1 := by
      obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
      apply half_axis hk (hs hy)
      exact fun x hx he => hn (mem_inter.mpr ⟨hy,(square_iff hk _).mp ⟨x,hx,he⟩⟩)
    rw [←prod_sdiff hd,prod_eq_one hp,mul_one,prod_congr rfl hn,prod_const,
      card_sdiff_of_subset hd,hc]
  rw [Trine.square,square_iff hk,mem_roots hk,neg_eq_neg_one_mul,mul_pow,
    productOf,←prod_pow,ht,←pow_add]
  exact neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ) ≠ 1)

theorem compute (hk : 20<k) (Q : TripleSet (2*k) Y) :
    extra (roots (2*k)) (key Y) = offset k (Y ∩ roots k).card := by
  have h₀ : 0 < k := by omega
  have hd : 3 ∣ 2*k ↔ 3 ∣ k := by omega
  rw [exact_count Q (by omega),Four.value,square_set h₀,offset]
  simp only [sign h₀ Q.sub Q.clean.size,hd]

end Four

end Trine

end Trace

end Directions
