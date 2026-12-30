/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.ResidueFan
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Ramification, absolute degree and a uniform dyadic error

The powers below the ramification index are independent because the
orders of nonzero summands are incongruent. This argument needs only a
uniformizer and works without choosing a completion.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.MarkedSlope
open LocalHasse

variable {F ι : Type*} [Field F] [CharZero F] {V : Gauge F}
  {p e n j r : ℕ} {u : F}

def Normalized (V : Gauge F) : Prop := ∃ u : F, u ≠ 0 ∧ V.ord u = 1

theorem Place.ord_nat_dvd (hp : Place V p e) (a : ℕ) (ha : a ≠ 0) :
    (e:ℤ) ∣ V.ord (a:F) := by
  have he := hp.positive
  have hv := hp.value
  rw [V.ord_natCast hp.prime (by omega) a ha,hv]
  exact dvd_mul_right ..

theorem Place.ord_int_dvd (hp : Place V p e) (a : ℤ) (ha : a ≠ 0) :
    (e:ℤ) ∣ V.ord (a:F) := by
  cases a with
  | ofNat a =>
    change (e:ℤ) ∣ V.ord (((a:ℤ):F))
    rw [Int.cast_natCast]
    exact hp.ord_nat_dvd a (by rintro rfl; exact ha rfl)
  | negSucc a =>
    rw [Int.cast_negSucc,V.ord_neg]
    simpa using hp.ord_nat_dvd (a+1) (by omega)

theorem Place.ord_rat_dvd (hp : Place V p e) (q : ℚ) (hq : q ≠ 0) :
    (e:ℤ) ∣ V.ord (q:F) := by
  have hi : (q:F) * (q.den:F) = (q.num:F) := by
    rw [Rat.cast_def,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  have hg := V.mul (Rat.cast_ne_zero.mpr hq) (Nat.cast_ne_zero.mpr q.den_ne_zero)
  rw [hi] at hg
  rw [eq_sub_of_add_eq hg.symm]
  exact dvd_sub (hp.ord_int_dvd q.num (Rat.num_ne_zero.mpr hq)) (hp.ord_nat_dvd _ q.den_ne_zero)

theorem Place.power_order (hp : Place V p e) (hu : u ≠ 0) (hv : V.ord u = 1)
    (i : Fin e) (q : ℚ) (hq : q ≠ 0) :
    V.ord (q • u^i.val) % e = i.val := by
  obtain ⟨k,hk⟩ := hp.ord_rat_dvd q hq
  rw [Rat.smul_def,V.mul (Rat.cast_ne_zero.mpr hq) (pow_ne_zero _ hu),hk,V.ord_pow hu,
    hv,one_mul,add_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]

omit [CharZero F] in
theorem sum_ne_of_ord_injective (V : Gauge F) (s : Finset ι) (f : ι → F)
    (h : ∃ i ∈ s, f i ≠ 0)
    (hd : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → V.ord (f i) = V.ord (f j) → i = j) :
    ∑ i ∈ s, f i ≠ 0 := by
  have hn : (s.filter fun i => f i ≠ 0).Nonempty := filter_nonempty_iff.mpr h
  obtain ⟨a,ha,hmin⟩ := exists_min_image _ (fun i => V.ord (f i)) hn
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  have hv : V.ge (V.ord (f a)+1) (∑ i ∈ s.erase a, f i) := by
    apply V.ge_sum
    intro i hi
    obtain ⟨hi,his⟩ := mem_erase.mp hi
    by_cases hz : f i = 0
    · exact Or.inl hz
    have hg := hmin i (mem_filter.mpr ⟨his,hz⟩)
    have hne : V.ord (f i) ≠ V.ord (f a) := fun he => hi (hd i his a ha hz ha' he)
    exact Or.inr (by omega)
  intro hz
  have he := add_sum_erase s f ha
  rw [hz] at he
  rw [← neg_eq_of_add_eq_zero_right he] at hv
  have hg := V.le_ord hv (neg_ne_zero.mpr ha')
  rw [V.ord_neg] at hg
  omega

theorem Place.independent (hp : Place V p e) (hu : u ≠ 0) (hv : V.ord u = 1) :
    LinearIndependent ℚ (fun i : Fin e => u^i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  by_contra hi
  refine sum_ne_of_ord_injective V univ (fun j => f j • u^j.val)
    ⟨i,mem_univ _,?_⟩ ?_ hf
  · exact smul_ne_zero hi (pow_ne_zero _ hu)
  intro j _ k _ hj hk he
  have hj' : f j ≠ 0 := by intro h; exact hj (by simp [h])
  have hk' : f k ≠ 0 := by intro h; exact hk (by simp [h])
  have hg := congrArg (fun z : ℤ => z % e) he
  simp only [hp.power_order hu hv j _ hj',hp.power_order hu hv k _ hk'] at hg
  exact Fin.ext (Int.ofNat_inj.mp hg)

theorem Place.degree [FiniteDimensional ℚ F] (hp : Place V p e) (hv : Normalized V) :
    e ≤ Module.finrank ℚ F := by
  obtain ⟨u,hu,hv⟩ := hv
  simpa using (hp.independent hu hv).fintype_card_le_finrank

theorem dyadic_mono (h : j ≤ r) : 2^j * (2+r) ≤ 2^r * (2+j) := by
  induction r, h using Nat.le_induction with
  | base => exact le_rfl
  | succ r _ ih =>
    rw [pow_succ]
    calc
      _ ≤ 2^j * (2*(2+r)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*(2^j * (2+r)) := by ring
      _ ≤ 2*(2^r * (2+j)) := Nat.mul_le_mul_left 2 ih
      _ = _ := by ring

theorem cost_dyadic (he : 0 < e) (h : 2^j * e ≤ n) :
    2^j * cost e n ≤ (2+j) * n := by
  have hj := (Nat.le_div_iff_mul_le he).mpr h
  have hf := Nat.le_log_of_pow_le (by decide : 1 < 2) hj
  have hk : 2^Nat.log 2 (n/e) * e ≤ n :=
    (Nat.le_div_iff_mul_le he).mp (Nat.pow_log_le_self _ (by have := pow_pos (by decide : 0 < 2) j; omega))
  calc
    _ = (2^j * (2+Nat.log 2 (n/e))) * e := by unfold cost; ring
    _ ≤ (2^Nat.log 2 (n/e) * (2+j)) * e := Nat.mul_le_mul_right _ (dyadic_mono hf)
    _ = (2+j) * (2^Nat.log 2 (n/e) * e) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hk

theorem Place.loss_dyadic [FiniteDimensional ℚ F] (hp : Place V p e) (hv : Normalized V)
    (hn : 2^j * Module.finrank ℚ F ≤ n) :
    2^j * loss p e n ≤ 2*((2+j)*n) := by
  have h := cost_dyadic hp.positive ((Nat.mul_le_mul_left _ (hp.degree hv)).trans hn)
  have hh := Nat.mul_le_mul_left (2^j) (hp.loss_le n)
  rw [mul_left_comm] at hh
  exact hh.trans (Nat.mul_le_mul_left 2 h)

end Directions.MarkedSlope
