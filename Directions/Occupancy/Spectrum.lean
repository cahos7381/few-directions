module

public import Directions.Occupancy.AllModels

/-!
# Arithmetic form and realization of the entire direction spectrum with a fixed gap

A standard example on 2q roots takes q consecutive powers of a generator.
The converse does not require that all patterns be standard examples.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Pointwise

namespace Phase

variable {g : ℂ} {q h k : ℕ}

/-- A run of k consecutive powers starting at one. -/
def arc (g : ℂ) (k : ℕ) := (range k).image (fun j => g^j)

theorem mem_arc {t : ℂ} : t ∈ arc g k ↔ ∃ j < k, g^j = t := by
  simp only [arc,mem_image,mem_range]

theorem card_arc (hg : IsPrimitiveRoot g (2*q)) (hk : k ≤ 2*q) : (arc g k).card = k := by
  rw [arc,card_image_of_injOn,card_range]
  intro i hi j hj
  exact hg.pow_inj ((mem_range.mp hi).trans_le hk) ((mem_range.mp hj).trans_le hk)

theorem half_neg (hg : IsPrimitiveRoot g (2*q)) (hq : 0 < q) : g^q = -1 := by
  have he : (g^q)^2 = (1 : ℂ)^2 := by
    rw [← pow_mul, mul_comm q, hg.pow_eq_one, one_pow]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left
    (hg.pow_ne_one_of_pos_of_lt hq.ne' (by omega))

theorem arc_products (hq : 0 < q) :
    arc g q * arc g q = arc g (2*q-1) := by
  ext x
  constructor
  · intro hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_arc.mp hv
    exact mem_arc.mpr ⟨i+j,by omega,pow_add ..⟩
  · intro hx
    obtain ⟨k,hk,rfl⟩ := mem_arc.mp hx
    let i := min k (q-1)
    have hi : i < q := by unfold i; omega
    have hj : k-i < q := by unfold i; omega
    exact mem_mul.mpr
      ⟨_,mem_arc.mpr ⟨i,hi,rfl⟩,_,mem_arc.mpr ⟨k-i,hj,rfl⟩,by
        rw [← pow_add, Nat.add_sub_of_le (show i ≤ k from min_le_left ..)]⟩

theorem arc_pattern (hg : IsPrimitiveRoot g (2*q)) (hq : 2 ≤ q) (he : Even q) :
    Pattern (arc g q) q := by
  refine ⟨he,hq,?_,card_arc hg (by omega),?_,?_⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_arc.mp hx
    rw [mem_roots (by omega), ← pow_mul, mul_comm, pow_mul,hg.pow_eq_one,one_pow]
  · intro x hx hn
    obtain ⟨j,hj,rfl⟩ := mem_arc.mp hx
    obtain ⟨i,hi,hi'⟩ := mem_arc.mp hn
    have he' : g^i = g^(q+j) := by rw [hi',pow_add,half_neg hg (by omega),neg_one_mul]
    have := hg.pow_inj (by omega : i < 2*q) (by omega : q+j < 2*q) he'
    omega
  · rw [arc_products (by omega),card_arc hg (by omega)]
    omega

theorem exists_pattern (hq : 2 ≤ q) (he : Even q) : ∃ S, Pattern S q :=
  ⟨_,arc_pattern (isPrimitiveRoot_exp _ (by omega : 2*q ≠ 0)) hq he⟩

end Phase

/-- The parameters that may contribute to the spectrum. -/
def Feasible (n m q h : ℕ) : Prop :=
  Even q ∧ 2 ≤ q ∧ Odd h ∧ n ≤ q*h+1 ∧ m = (2*q-1)*h

variable {n m q h : ℕ}

theorem dir_add (hq : 2 ≤ q) (h : ℕ) : (2*q-1)*h+h = 2*(q*h) := by
  rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.mul_le_mul_right h (by omega : 1 ≤ 2*q)
    |>.trans' (le_of_eq (one_mul h).symm)),Nat.mul_assoc]

theorem Feasible.realize (hs : Feasible n m q h) (hm : m+5 ≤ 2*n) :
    ∃ P : Finset ℂ, P.card = n ∧ InPattern P 0 q h := by
  obtain ⟨he,hq,ho,hn,rfl⟩ := hs
  obtain ⟨S,hS⟩ := Phase.exists_pattern hq he
  have hc := Phase.card_lift ho.pos hS.units
  rw [hS.size] at hc
  have hi := dir_add hq h
  obtain ⟨B,_,hb,hb'⟩ := exists_subsuperset_card_eq
    (empty_subset (Phase.lift h S)) (show (∅ : Finset ℂ).card ≤ n-1 by simp) (by omega)
  have hf : Phase.Fits B S q h := ⟨hS,ho,hb,by rw [card_sdiff_of_subset hb]; omega⟩
  exact ⟨insert 0 B,by rw [card_insert_of_notMem hf.zero]; omega,
    AffineEquiv.refl _ _,B,S,rfl,by change (insert 0 B).image id = _; rw [image_id],hf⟩

theorem Feasible.mem (hs : Feasible n m q h) (hm : m+5 ≤ 2*n) : m ∈ spectrum n := by
  obtain ⟨P,hP,hb⟩ := hs.realize hm
  obtain ⟨hg,hi,hl⟩ := hb.valid
  exact ⟨P,0,hP,hg,hi,hl.trans hs.2.2.2.2.symm⟩

theorem spectrum_near_two_iff (hm : m+10^53 ≤ 2*n) :
    m ∈ spectrum n ↔ ∃ q h, Feasible n m q h := by
  constructor
  · rintro ⟨P,p,rfl,hg,hi,hl⟩
    obtain ⟨q,h,hs,hd⟩ := (cyclic_iff hm).mp ⟨hg,hi,hl⟩
    obtain ⟨he,hq,ho,hn⟩ := hs.parameters
    exact ⟨q,h,he,hq,ho,hn,hd⟩
  · rintro ⟨q,h,hs⟩
    exact hs.mem (by omega)

theorem Feasible.odd (hs : Feasible n m q h) : Odd m := by
  obtain ⟨he,hq,ho,_,rfl⟩ := hs
  exact Odd.mul (by rw [Nat.odd_iff]; omega) ho

theorem Feasible.gap (hs : Feasible n m q h) : 2*n ≤ m+h+2 := by
  obtain ⟨_,hq,_,hn,rfl⟩ := hs
  rw [dir_add hq]
  omega

/-- An equivalent divisor test, well-defined even without a primality condition. -/
theorem feasible_iff :
    (∃ q h, Feasible n m q h) ↔
    Odd m ∧ ∃ d h, d % 4 = 3 ∧ m = d*h ∧ 2*n ≤ m+h+2 := by
  constructor
  · rintro ⟨q,h,hs⟩
    have hq := hs.2.1
    obtain ⟨i,hi⟩ := hs.1
    exact ⟨hs.odd,2*q-1,h,by omega,hs.2.2.2.2,hs.gap⟩
  · rintro ⟨ho,d,h,hd,hm,hle⟩
    let q := (d+1)/2
    have he : Even q := ⟨d/4+1,by unfold q; omega⟩
    have hq : 2 ≤ q := by unfold q; omega
    have hf : m = (2*q-1)*h := by rw [show 2*q-1 = d by unfold q; omega, hm]
    have hh : Odd h := by rw [hm] at ho; exact (Nat.odd_mul.mp ho).2
    have := dir_add hq h
    exact ⟨q,h,he,hq,hh,by omega,hf⟩

theorem spectrum_factor_iff (hm : m+10^53 ≤ 2*n) :
    m ∈ spectrum n ↔
    Odd m ∧ ∃ d h, d % 4 = 3 ∧ m = d*h ∧ 2*n ≤ m+h+2 :=
  (spectrum_near_two_iff hm).trans feasible_iff

theorem prime3 {d : ℕ} (hd : d%4 = 3) : ∃ p, Nat.Prime p ∧ p%4 = 3 ∧ p ∣ d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    by_cases he : p%4 = 3
    · exact ⟨p,hp,he,hpd⟩
    obtain ⟨k,rfl⟩ := hpd
    have hk : k%4 = 3 := by
      rw [Nat.mul_mod] at hd
      have hh := Nat.mod_lt p (by decide : 0 < 4)
      interval_cases p%4 <;> omega
    have hlt : k < p*k := by
      have := Nat.mul_le_mul_right k hp.two_le
      omega
    obtain ⟨l,hl,hl',hdvd⟩ := ih k hlt hk
    exact ⟨l,hl,hl',hdvd.trans (dvd_mul_left _ _)⟩

/-- A prime divisor criterion for the geometry. It suffices to test the
smallest prime factor congruent to three modulo four, if any. -/
theorem feasible_prime_iff :
    (∃ q h, Feasible n m q h) ↔
    Odd m ∧ ∃ p, Nat.Prime p ∧ p%4 = 3 ∧ p ∣ m ∧ 2*n ≤ m + m/p + 2 := by
  rw [feasible_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨d,h,hd,rfl,hle⟩
    obtain ⟨p,hp,hp3,hpd⟩ := prime3 hd
    have hd' := Nat.le_of_dvd (by omega : 0 < d) hpd
    have hh := (Nat.le_div_iff_mul_le hp.pos).mpr
      (show h*p ≤ d*h by rw [mul_comm]; exact Nat.mul_le_mul_right h hd')
    exact ⟨p,hp,hp3,hpd.trans (dvd_mul_right _ _),by omega⟩
  · rintro ⟨p,_,hp3,hpd,hle⟩
    exact ⟨p,m/p,hp3,(Nat.mul_div_cancel' hpd).symm,hle⟩

theorem spectrum_prime_iff (hm : m+10^53 ≤ 2*n) :
    m ∈ spectrum n ↔
    Odd m ∧ ∃ p, Nat.Prime p ∧ p%4 = 3 ∧ p ∣ m ∧ 2*n ≤ m + m/p + 2 :=
  (spectrum_near_two_iff hm).trans feasible_prime_iff

end Directions
