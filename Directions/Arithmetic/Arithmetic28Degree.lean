module

public import Directions.Arithmetic.Arithmetic28Cross
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The cyclotomic obstruction for one regular orbit of directions

For a subfield K of ℝ of degree d, a primitive step w with trace in K
forces φ(order w) to divide 2d. The largest admissible order is computed
by a finite search, using the elementary estimate n ≤ 2φ(n)².
-/

@[expose] public section

noncomputable section
open Finset Complex

namespace Directions.Arithmetic

variable {K : IntermediateField ℚ ℝ} {P : Finset ℂ} {z w : ℂ} {h n d : ℕ}

open Polynomial in
theorem degree_dvd (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K]
    (hh : 0<h) (hw : IsPrimitiveRoot w h) (ht : ∃ t ∈ K, (t:ℂ) = w + w⁻¹) :
    h.totient ∣ 2 * Module.finrank ℚ K := by
  obtain ⟨t,ht,he⟩ := ht
  let u : K := ⟨t,ht⟩
  have hu : algebraMap K ℂ u = w+w⁻¹ := he
  let p : K[X] := C 1 * X^2 + C (-u) * X + C 1
  have hp : p.natDegree=2 := natDegree_quadratic one_ne_zero
  have hne : p≠0 := fun e => by rw [e,natDegree_zero] at hp; contradiction
  have hroot : aeval w p = 0 := by
    simp only [p,map_add,map_mul,map_pow,aeval_C,aeval_X,map_one,map_neg,hu]
    have hw0 := hw.ne_zero hh.ne'
    field_simp
    ring
  have hdeg : (minpoly K w).natDegree ≤ 2 :=
    (natDegree_le_of_dvd (minpoly.dvd K w hroot) hne).trans_eq hp
  have hi : IsIntegral K w := (hw.isIntegral hh).tower_top
  have hpos := minpoly.natDegree_pos hi
  have h2 : (minpoly K w).natDegree ∣ 2 := by
    have : (minpoly K w).natDegree = 1 ∨ (minpoly K w).natDegree = 2 := by omega
    rcases this with e|e <;> simp [e]
  let L := IntermediateField.adjoin K ({w}:Set ℂ)
  let x : L := ⟨w,IntermediateField.mem_adjoin_simple_self K w⟩
  have hx : IsPrimitiveRoot x h :=
    IsPrimitiveRoot.of_map_of_injective (f:=L.val) hw L.val.injective
  have hl : h.totient ∣ Module.finrank ℚ L := by
    rw [←natDegree_cyclotomic h ℚ,cyclotomic_eq_minpoly_rat hx hh]
    exact minpoly.degree_dvd (hx.isIntegral hh).tower_top
  rw [←Module.finrank_mul_finrank ℚ K L, IntermediateField.adjoin.finrank hi] at hl
  rw [mul_comm 2]
  exact hl.trans (mul_dvd_mul_left _ h2)

/-- Odd arguments satisfy the sharper version without the factor two. -/
theorem totient_sq (n : ℕ) :
    n ≤ 2*n.totient^2 ∧ (Odd n → n ≤ n.totient^2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n≤1
    · interval_cases n <;> norm_num
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
    have pm : 0<m := Nat.pos_of_ne_zero (fun e => by simp [e] at he)
    have hm := ih m (by nlinarith [hp.two_le])
    by_cases h2 : p=2
    · subst p
      refine ⟨?_,by simp⟩
      rcases Nat.even_or_odd m with ho|ho
      · rw [Nat.totient_mul_of_dvd (even_iff_two_dvd.mp ho)]
        nlinarith [hm.1]
      rw [Nat.totient_two_mul_of_odd ho]
      exact Nat.mul_le_mul_left _ (hm.2 ho)
    have hp3 : 3≤p := by have := hp.two_le; omega
    have hq : p ≤ p.totient ^ 2 := by
      rw [Nat.totient_prime hp]
      have : p = p-1+1 := by omega
      nlinarith
    have hs : p*m.totient^2 ≤ (p*m).totient^2 := by
      refine (Nat.mul_le_mul_right _ hq).trans ?_
      rw [←mul_pow]
      exact Nat.pow_le_pow_left (Nat.totient_super_multiplicative p m) _
    constructor
    · have := Nat.mul_le_mul_left p hm.1
      rw [show p*(2*m.totient^2) = 2*(p*m.totient^2) by ring] at this
      omega
    exact fun ho => (Nat.mul_le_mul_left _ (hm.2 (Nat.odd_mul.mp ho).2)).trans hs

/-- Maximal order allowed by the cyclotomic degree. -/
def capacity (d : ℕ) : ℕ :=
  ((range (8*d^2+1)).filter (fun n => n.totient ∣ 2*d)).sup id

theorem le_capacity (hd : 0<d) (h : n.totient ∣ 2*d) : n ≤ capacity d := by
  have hq := Nat.le_of_dvd (by omega : 0<2*d) h
  have hn : n ≤ 8*d^2 := by nlinarith [(totient_sq n).1]
  exact le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)

theorem capacity_le (d : ℕ) : capacity d ≤ 8*d^2 := by
  unfold capacity
  refine Finset.sup_le ?_
  intro n hn
  exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hn).1)

theorem capacity_six (hd : 0<d) : 6 ≤ capacity d := by
  apply le_capacity hd
  rw [show Nat.totient 6 = 2 by decide]
  exact dvd_mul_right _ _

theorem capacity_one : capacity 1 = 6 := by
  apply le_antisymm _ (capacity_six (by decide))
  unfold capacity
  refine Finset.sup_le ?_
  intro n hn
  obtain ⟨h,hq⟩ := mem_filter.mp hn
  have hn : n < 9 := mem_range.mp h
  interval_cases n <;> first | decide | exact absurd hq (by decide)

/-- Four consecutive codes of an h-orbit in any frame force the degree obstruction. -/
theorem Over.four [FiniteDimensional ℚ K] (hp : Over K P) (F : PlaneMap)
    (hh : 1<h) (hw : IsPrimitiveRoot w h)
    (ha : z∈codes (P.image F)) (hb : w*z∈codes (P.image F))
    (hc : w^2*z∈codes (P.image F)) (hd : w^3*z∈codes (P.image F)) :
    h.totient ∣ 2*Module.finrank ℚ K :=
  degree_dvd K (by omega) hw (hp.trace F (hw.ne_zero (by omega)) (hw.ne_one hh) ha hb hc hd)

theorem Over.orbit [FiniteDimensional ℚ K] (hp : Over K P) (F : PlaneMap)
    (hh : 1<h) (hz : ∀ c∈roots h, c*z∈codes (P.image F)) :
    h.totient ∣ 2*Module.finrank ℚ K := by
  let w := exp (2*Real.pi*I/h)
  have hw : IsPrimitiveRoot w h := isPrimitiveRoot_exp h (by omega)
  have h0 : 0<h := by omega
  have hw' (j : ℕ) : w^j ∈ roots h :=
    (mem_roots h0).mpr (by rw [←pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow])
  exact hp.four F hh hw (by simpa using hz 1 (one_mem_roots h0))
    (hz w (by simpa using hw' 1)) (hz _ (hw' 2)) (hz _ (hw' 3))

theorem Over.period [FiniteDimensional ℚ K] (hp : Over K P) (F : PlaneMap)
    (hn : 0 < (lines P).card) (hh : 1<h) (hs : Corona.Periodic (codes (P.image F)) h) :
    h.totient ∣ 2*Module.finrank ℚ K := by
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (codes (P.image F)).card by
    rw [card_codes_affine,←card_lines];exact hn)
  exact hp.orbit F hh (z:=z) (fun c hc => hs c hc z hz)

end Directions.Arithmetic
