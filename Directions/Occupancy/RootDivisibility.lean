module

public import Directions.Occupancy.Tangents
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# A divisibility test for products of differences of roots of unity

If u² ≠ 1, v² ≠ 1 and (1−u)(1−v)/2 is an algebraic integer,
then u and v are fourth roots. Only geometric sums and the fact
that a rational algebraic integer is an integer are used.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

variable {u v z : ℂ} {n k : ℕ}

theorem integral_root (hn : 0 < n) (hu : u^n = 1) : IsIntegral ℤ u :=
  IsIntegral.of_pow hn (by rw [hu]; exact isIntegral_one)

theorem odd_half (ho : Odd n) (hi : IsIntegral ℤ ((n : ℂ)/2)) : False := by
  obtain ⟨a,ha⟩ := hi.mem_range_ratCast_iff.mp ⟨(n : ℚ)/2,by push_cast; rfl⟩
  have ht : (a : ℂ)*2 = n := (eq_div_iff two_ne_zero).mp ha
  have he : a*2 = (n : ℤ) := by exact_mod_cast ht
  rw [Nat.odd_iff] at ho
  omega

theorem geom_factor (hi : IsIntegral ℤ u) (s : ℕ) :
    ∃ b : ℂ, IsIntegral ℤ b ∧ (1-u)*b = 1-u^s := by
  refine ⟨∑ i ∈ range s, u^i,IsIntegral.sum _ (fun i _ => hi.pow i),?_⟩
  linear_combination -(mul_geom_sum u s)

theorem odd_factor (hi : IsIntegral ℤ u) (hu : u^k ≠ 1) (hm : (u^k)^n = 1) :
    ∃ b : ℂ, IsIntegral ℤ b ∧ (1-u)*b = n := by
  have hs : ∑ i ∈ range n, (u^k)^i = 0 := by
    apply (mul_eq_zero.mp (show (∑ i ∈ range n, (u^k)^i) * (u^k-1) = 0 by
      rw [geom_sum_mul,hm,sub_self])).resolve_right
    exact sub_ne_zero.mpr hu
  choose b hb he using fun i => geom_factor hi (k*i)
  refine ⟨∑ i ∈ range n, b i,IsIntegral.sum _ (fun i _ => hb i),?_⟩
  simp only [mul_sum,he,pow_mul,sum_sub_distrib,hs,sum_const,card_range,
    nsmul_eq_mul,mul_one,sub_zero]

theorem fourth_factor (hu : u^2 = -1) : (1-u)^2*u = 2 := by
  linear_combination (u-2)*hu

theorem eighth_factor (hi : IsIntegral ℤ u) (hu : u^4 = -1) :
    ∃ b : ℂ, IsIntegral ℤ b ∧ (1-u)^4*b = 2 := by
  obtain ⟨b,hb,he⟩ := geom_factor hi 5
  rw [show (5:ℕ)=4+1 by decide,pow_succ,hu,neg_one_mul,sub_neg_eq_add] at he
  have he' : (1-u)^2*b = 1-u^2 := by
    rw [pow_two,mul_assoc,he]; ring
  refine ⟨b^2*u^2,(hb.pow 2).mul (hi.pow 2),?_⟩
  rw [show (4:ℕ)=2*2 by decide,pow_mul,← mul_assoc,← mul_pow,he']
  exact fourth_factor (by rw [← pow_mul]; exact hu)

/-- For k=2 or 4, (1-u)^k divides twice an odd integer in the ring of
algebraic integers whenever u^k is a nonidentity root of unity. -/
theorem clears (hk : k = 2 ∨ k = 4) (hn : 0 < n) (ht : u^n = 1) (hu : u^k ≠ 1) :
    ∃ m : ℕ, Odd m ∧ ∃ z : ℂ, IsIntegral ℤ z ∧ (1-u)^k*z = 2*m := by
  have hi := integral_root hn ht
  have hdiv := orderOf_dvd_of_pow_eq_one (show (u^k)^n = 1 by
    rw [← pow_mul,mul_comm,pow_mul,ht,one_pow])
  have hm := pow_orderOf_eq_one (u^k)
  rcases Nat.even_or_odd (orderOf (u^k)) with he | ho
  · obtain ⟨s,hs⟩ := he
    have ha : (u^s)^k = -1 := by
      have he' : ((u^s)^k)^2 = (1 : ℂ)^2 := by
        rw [← pow_mul u s k,mul_comm s,pow_mul u k s,← pow_mul,mul_two,← hs,hm,one_pow]
      refine (sq_eq_sq_iff_eq_or_eq_neg.mp he').resolve_left ?_
      intro hx
      rw [← pow_mul,mul_comm s,pow_mul] at hx
      have hle := Nat.le_of_dvd (show 0 < s by have := Nat.pos_of_dvd_of_pos hdiv hn; omega)
        (orderOf_dvd_of_pow_eq_one hx)
      have := Nat.pos_of_dvd_of_pos hdiv hn
      omega
    obtain ⟨b,hb,hb'⟩ := geom_factor hi s
    have hfactor : ∃ c : ℂ, IsIntegral ℤ c ∧ (1-u^s)^k*c = 2 := by
      rcases hk with rfl|rfl
      · exact ⟨_,hi.pow s,fourth_factor ha⟩
      exact eighth_factor (hi.pow s) ha
    obtain ⟨c,hc,hc'⟩ := hfactor
    exact ⟨1,by decide,b^k*c,(hb.pow k).mul hc,by
      rw [← mul_assoc,← mul_pow,hb',hc',Nat.cast_one,mul_one]⟩
  obtain ⟨b,hb,hb'⟩ := odd_factor hi hu hm
  have h2 : IsIntegral ℤ (2 : ℂ) := by simpa using (isIntegral_natCast (R := ℤ) (B := ℂ) 2)
  refine ⟨_,ho.pow (n := k),b^k*2,(hb.pow k).mul h2,?_⟩
  rw [← mul_assoc,← mul_pow,hb',Nat.cast_pow,mul_comm]

theorem fourth_of_integral (hn : 0 < n) (ht : u^n = 1) (hv : v^n = 1)
    (hv' : v^2 ≠ 1) (hi : IsIntegral ℤ z) (he : (1-u)*(1-v) = 2*z) : u^4 = 1 := by
  by_contra hu
  obtain ⟨a,ha,r,hr,hr'⟩ := clears (Or.inr rfl) hn ht hu
  obtain ⟨b,hb,s,hs,hs'⟩ := clears (Or.inl rfl) hn hv hv'
  have hc : ((a*b^2 : ℕ) : ℂ)/2 = z^4*r*s^2 := by
    apply mul_left_cancel₀ (show (16 : ℂ) ≠ 0 by norm_num)
    calc
      _ = (2*a)*(2*(b : ℂ))^2 := by push_cast; ring
      _ = ((1-u)^4*r)*((1-v)^2*s)^2 := by rw [hr',hs']
      _ = ((1-u)*(1-v))^4*r*s^2 := by ring
      _ = 16*(z^4*r*s^2) := by rw [he]; ring
  exact odd_half (ha.mul hb.pow) (by rw [hc]; exact ((hi.pow 4).mul hr).mul (hs.pow 2))

end Chord

end Directions
