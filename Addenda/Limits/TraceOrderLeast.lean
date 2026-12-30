module

public import Addenda.Limits.TraceOrderMinimal

/-!
# The exact least period of a finite union of divisibility classes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Frequency

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
  {n m i j k l h N J M : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {R : Finset ℂ → Prop} {ι : Type} {a : ι} {f : ι → ℝ}
variable {B : Set ℕ} {d e b r : ℕ}

theorem adjust_gcd (hd : 0<d) (h : ℕ) : ∃ k : ℕ,d∣d.gcd h+k*h := by
  let r := -(d.gcdB h)
  let k := (r%d).toNat
  have hn : (d:ℤ)≠0 := by exact_mod_cast hd.ne'
  have he : (k:ℤ)=r%d := Int.toNat_of_nonneg (Int.emod_nonneg _ hn)
  refine ⟨k,?_⟩
  have ht : (d:ℤ)∣((d.gcd h:ℕ):ℤ)+(k:ℤ)*h := by
    refine ⟨d.gcdA h-r/d*h,?_⟩
    rw [Nat.gcd_eq_gcd_ab,he,Int.emod_def]
    unfold r
    ring
  exact_mod_cast ht

theorem recurs.steps (hh : recurs B h) :
    ∃ b : ℕ,∀ M≥b,∀ k : ℕ,M∈B ↔ M+k*h∈B := by
  obtain ⟨b,hb⟩ := hh
  refine ⟨b,fun M hm k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact ih.trans (hb _ (hm.trans (Nat.le_add_right ..)))

theorem period_multiple (hp : patterned n B) (hn : 0<n) (hh : recurs B h)
    (hd : d∈tests n B) : d.gcd h∈tests n B := by
  obtain ⟨k,hk⟩ := adjust_gcd (test_bounds hd).1 h
  obtain ⟨b,hb⟩ := hh.steps
  let L := probe n+(b+1)*(tinyCost n).factorial
  let M := d.gcd h * L
  have hg := Nat.gcd_pos_of_pos_left h (test_bounds hd).1
  have hm : L≤M := Nat.le_mul_of_pos_left _ hg
  have ht : primitiveBound n≤M := ((probe_large (n:=n) (d:=1) (by decide)).trans
    (by simp [L])).trans hm
  have hu : b≤M := by
    apply le_trans _ hm
    exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right (b+1) (Nat.factorial_pos _)).trans
      (Nat.le_add_left ..))
  have hv : M∈B := by
    apply (hb _ hu (k*L)).mpr
    apply ((mem_tests hp hn).mp hd).2.2 _ (ht.trans (Nat.le_add_right ..))
    change d∣d.gcd h*L+k*L*h
    rw [show d.gcd h*L+k*L*h=(d.gcd h+k*h)*L by ring]
    exact dvd_mul_of_dvd_left hk _
  obtain ⟨e,he,hw⟩ := (test_union hp hn ht).mp hv
  have hd' := test_bounds hd
  have he' := test_bounds he
  have hdv : e∣d.gcd h := by
    apply (probe_dvd he'.1 he'.2).mp
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (Nat.dvd_factorial he'.1 he'.2) (b+1)) (d.gcd h))).mpr
    rwa [←mul_add]
  exact (mem_tests hp hn).mpr ⟨hg,(Nat.le_of_dvd hd'.1 (Nat.gcd_dvd_left ..)).trans hd'.2,
    fun N hN hdN => ((mem_tests hp hn).mp he).2.2 _ hN (dvd_trans hdv hdN)⟩

theorem least_cycle (hp : patterned n B) (hn : 0<n) :
    recurs B h ↔ cycleSize n B∣h := by
  constructor
  · intro hh
    apply Finset.lcm_dvd
    intro d hd
    have hw := period_multiple hp hn hh (basic_test hd)
    have he := (mem_filter.mp hd).2 _ hw (Nat.gcd_dvd_left d h)
    exact he ▸ Nat.gcd_dvd_right d h
  intro hh
  exact ⟨_,fun _ => cycle_repeats hp hn hh⟩

theorem test_prime (hp : patterned n B) (hn : 0<n)
    (hd : 0<d) (hl : d≤tinyCost n) (hr : Nat.Prime r) (ht : primitiveBound n≤r) :
    d∈tests n B ↔ d*r∈B := by
  have hm := ht.trans (Nat.le_mul_of_pos_left r hd)
  constructor
  · intro hv
    exact ((mem_tests hp hn).mp hv).2.2 _ hm (dvd_mul_right ..)
  intro h
  obtain ⟨e,he,hw⟩ := (test_union hp hn hm).mp h
  obtain ⟨he',he''⟩ := test_bounds he
  have hv : e<r := he''.trans_lt ((tiny_lt hn).trans_le ht)
  have hc := (hr.coprime_iff_not_dvd.mpr fun hdv => hv.not_ge (Nat.le_of_dvd he' hdv)).symm
  have hb := hc.dvd_of_dvd_mul_right hw
  exact (mem_tests hp hn).mpr ⟨hd,hl,fun M hm' hM =>
    ((mem_tests hp hn).mp he).2.2 _ hm' (dvd_trans hb hM)⟩

end Turn.Frequency

end Directions
