module

public import Lift30.Background.Orders.OrbitSplit

/-!
# Restriction at odd and twice odd orders, and separated phases
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Torsion

variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {p q u v t w : ℂ} {h m : ℕ}

theorem Sample.odd (a : Sample T x y p q h) (ho : Odd h) : T.card ≤ 12 := by
  by_cases hs : Splits p q
  · exact (a.split_two hs).trans (by decide)
  obtain ⟨u,v,hu,hv,ha⟩ := a.arc.scales
  obtain ⟨G,hG,h⟩ := a.moves hs a.pos (Nat.coprime_two_left.mpr ho) hu hv ha
  exact hG.square (u^2) (v^2) (pow_ne_zero _ hu)
    (pow_ne_zero _ hv) T (Subset.refl _) (fun i hi => by
      simpa only [mul_pow] using h i hi)

theorem Sample.twice (a : Sample T x y p q (2*m)) (ho : Odd m) : T.card ≤ 48 := by
  by_cases hs : Splits p q
  · exact (a.split_two hs).trans (by decide)
  obtain ⟨u,v,hu,hv,ha⟩ := a.arc.scales
  have hcop : (m+2).Coprime (2*m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_add_self_left,Nat.coprime_two_right];exact ho
    rw [Nat.coprime_self_add_left,Nat.coprime_two_left];exact ho
  obtain ⟨G,hG,h⟩ := a.moves hs a.pos hcop hu hv ha
  have := a.pos
  obtain ⟨s,t,hs,ht,S,hS,hb,hst⟩ := ha.part (by omega)
  have := hG.square (s*u^2) (t*v^2) (mul_ne_zero hs.ne (pow_ne_zero _ hu))
    (mul_ne_zero ht.ne (pow_ne_zero _ hv)) S hS (fun i hi => by
      simpa only [pow_add,(hst i hi).1,(hst i hi).2,mul_pow,mul_assoc] using h i (hS hi))
  omega

theorem Sample.phase (a : Sample T x y p q h) (hi : Distinct T x p)
    (hx : ∀ i ∈ T, (x i)^h = u^h) (hy : ∀ i ∈ T, (y i)^h = v^h)
    (hc : 52 < T.card) : (v/u)^(2*h) = (-1)^h ∧ ‖delta p q‖ < 2 := by
  obtain ⟨i,h₁,j,h₂,he,hd⟩ := a.paired hi hc
  have hr (i) (hi : i ∈ double T x y p q) : (y i / x i)^h = (v/u)^h := by
    have h := (mem_filter.mp hi).1
    rw [div_pow,div_pow,hx i h,hy i h]
  refine ⟨?_,hd⟩
  rw [pow_mul',pow_two,←hr i h₁]
  calc
    _ = (y i / x i)^h * (y j / x j)^h := by rw [hr i h₁,hr j h₂]
    _ = _ := by rw [←mul_pow,he]

end Torsion

end Directions
