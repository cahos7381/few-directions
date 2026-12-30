/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalCompletion
/-!
# Finite nets in the valuation unit ball of a number field

Use the residue characteristic to choose a single contracting integer.
For each precision, the numerator and the unit denominator modulo its
power determine a cell of diameter less than the requested precision.
-/

@[expose] public section
noncomputable section
open NumberField Filter Metric UniformSpace
open scoped Classical

namespace Directions.BandGap.Lift.Adic

open LatticeGap

variable {K : Type} [Field K] [NumberField K] (v : Place K) {b : NNReal} (hb : 1 < b)

theorem small_integer :
    v.adicAbv hb (residuePrime v : K) < 1 := by
  rw [v.adicAbv_lt_one_iff hb,val_nat_lt_one]

theorem code_bound {m : ℕ}
    {x y : 𝓞 K}
    (hx : Ideal.Quotient.mk (Ideal.span {((residuePrime v : 𝓞 K)^m)}) x =
      Ideal.Quotient.mk (Ideal.span {((residuePrime v : 𝓞 K)^m)}) y) :
    v.adicAbv hb (algebraMap (𝓞 K) K x - algebraMap (𝓞 K) K y) ≤
      (v.adicAbv hb (residuePrime v : K)) ^ m := by
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hx)
  rw [←map_sub,hz,map_mul,map_pow,map_natCast,map_mul,map_pow]
  exact mul_le_of_le_one_right (by positivity) (v.adicAbv_coe_le_one hb z)

def unitSet : Set K := {x | v.adicAbv hb x ≤ 1}

theorem represent (x : unitSet v hb) : ∃ (n : 𝓞 K) (d : v.asIdeal.primeCompl),
    x.val * algebraMap (𝓞 K) K d.val = algebraMap (𝓞 K) K n := by
  apply v.exists_primeCompl_mul_eq_of_integer
  have hx := x.property
  change v.adicAbv hb x.val ≤ 1 at hx
  rw [v.adicAbv_apply hb,← NNReal.coe_one,NNReal.coe_le_coe,
    WithZeroMulInt.toNNReal_le_one_iff hb] at hx
  exact hx

theorem finite_codes (ε : ℝ) (hε : 0 < ε) :
    ∃ (I : Type) (_ : Finite I) (f : unitSet v hb → I),
      ∀ x y : unitSet v hb, f x = f y → v.adicAbv hb (x.val-y.val) < ε := by
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hε (small_integer v hb)
  let a : 𝓞 K := (residuePrime v : 𝓞 K)^m
  let J := Ideal.span ({a} : Set (𝓞 K))
  have hJ : J ≠ ⊥ := by
    rw [ne_eq,Ideal.span_singleton_eq_bot]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (prime_residue v).ne_zero)
  let : Finite (𝓞 K ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
  choose n d he using represent v hb
  let A := algebraMap (𝓞 K) K
  let f := fun x : unitSet v hb => (Ideal.Quotient.mk J (n x),Ideal.Quotient.mk J (d x).val)
  refine ⟨_,inferInstance,f,?_⟩
  intro x y hxy
  have h₁ := (code_bound v hb (m:=m) (x:=n x) (y:=n y) (congrArg Prod.fst hxy)).trans_lt hm
  have h₂ := (code_bound v hb (m:=m) (x:=(d x).val) (y:=(d y).val)
    (congrArg Prod.snd hxy)).trans_lt hm
  have h₃ : v.adicAbv hb (A (d x).val) = 1 :=
    (v.adicAbv_coe_eq_one_iff hb _).mpr (d x).property
  have h₄ : (x.val-y.val)*A (d x).val =
      (A (n x)-A (n y)) + y.val*(A (d y).val-A (d x).val) := by
    rw [sub_mul,show x.val*A _ = A _ from he x,mul_sub,show y.val*A _ = A _ from he y]
    ring
  rw [←mul_one (v.adicAbv hb (x.val-y.val)),←h₃,←map_mul,h₄]
  apply lt_of_le_of_lt (v.isNonarchimedean_adicAbv hb _ _)
  apply max_lt h₁
  rw [map_mul]
  apply lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) y.property)
  rw [← neg_sub,map_neg_eq_map]
  exact h₂

theorem bounded_unit :
    letI := (v.adicAbv hb : AbsoluteValue K ℝ).toNormedField
    TotallyBounded {x : K | ‖x‖ ≤ 1} := by
  let := (v.adicAbv hb : AbsoluteValue K ℝ).toNormedField
  apply bounded_of_codes
  intro ε hε
  obtain ⟨I,hI,f,hf⟩ := finite_codes v hb ε hε
  exact ⟨I,hI,f,fun x y he => by rw [dist_eq_norm];exact hf x y he⟩

theorem local_field :
    ∃ (E : Type) (_ : NormedField E) (_ : ProperSpace E) (φ : K →+* E),
      (∀ x, ‖φ x‖ = v.adicAbv hb x) ∧
      (∀ x y z : E, dist x z ≤ max (dist x y) (dist y z)) := by
  let := (v.adicAbv hb : AbsoluteValue K ℝ).toNormedField
  have ha : (residuePrime v : K) ≠ 0 := Nat.cast_ne_zero.mpr (prime_residue v).ne_zero
  exact ⟨Completion K,inferInstance,proper_completion (bounded_unit v hb) ha (small_integer v hb),
    Completion.coeRingHom,Completion.norm_coe,ultra_completion (v.isNonarchimedean_adicAbv hb)⟩

end Directions.BandGap.Lift.Adic
