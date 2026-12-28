module

public import Directions.NearMinimum.DilationMidpoint

/-!
# Normalized displacements without a conic six-set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Dilations

open Corners Grid Views
open scoped Classical

variable {P S O X Y A B U V : Finset ℂ} {s : ℂ → ℝ} {p q x y u v z w a b : ℂ}
    {n r k c m L N K M T H W R : ℕ} {f : ℝ × ℂ} {i j l : ℂ × ℂ} {t α β : ℝ}
    {G : Finset (ℝ × ℂ)}

theorem additive_small (hp : General P) (hs : NoSix P) : additive P ≤ 4*P.card^2 := by
  rw [additive,energy_sum,sq,mul_comm 4,←card_product]
  apply sum_le_card_nsmul
  intro i _
  refine le_trans ?_ (at_most_four hp hs (i.1+i.2))
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    change x+y=i.1+i.2 at he
    exact mem_filter.mpr ⟨(mem_product.mp h).1,by
      change i.1+i.2-x ∈ P
      rw [←he,add_sub_cancel_left]
      exact (mem_product.mp h).2⟩
  intro x hx y hy he
  have h : x.1+x.2 = y.1+y.2 := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  exact Prod.ext he (add_left_cancel ((congrArg (· + x.2) he.symm).trans h))

theorem sidon (hp : General P) (hs : NoSix P) (hv : Valid s P) :
    P.card^6 ≤ 262144*((P ×ˢ P).image (view s)).card^5 := by
  rcases Nat.eq_zero_or_pos P.card with hn|hn
  · rw [hn,zero_pow (by decide)]
    omega
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hn 2)
  linarith only [expansion hp hv,Nat.mul_le_mul_right (((P ×ˢ P).image (view s)).card^5)
    (additive_small hp hs)]

end Dilations

end Directions
