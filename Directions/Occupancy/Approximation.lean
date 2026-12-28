module

public import Directions.Occupancy.Roots
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Model finite unit-circle configurations by roots of unity

Approximate a Hamel basis pointwise by rationals. Normalizing at one turn
keeps all multiplicative relations exact. On a prescribed finite set one
eventually avoids every accidental equality as well.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Approximation

open Filter Topology

theorem rational : ∃ f : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x : ℝ,
    Tendsto (fun n => (f n x : ℝ)) atTop (𝓝 x) := by
  classical
  let b := Module.Free.chooseBasis ℚ ℝ
  choose q _ _ hq using fun i =>
    Rat.denseRange_cast.exists_seq_strictMono_tendsto Rat.cast_strictMono.monotone (b i)
  refine ⟨fun n => b.constr ℚ (fun i => q i n), fun x => ?_⟩
  have eq := b.linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at eq
  suffices Tendsto (fun n => ∑ i ∈ (b.repr x).support,
      (b.repr x i : ℝ) * (q i n : ℝ)) atTop
      (𝓝 (∑ i ∈ (b.repr x).support, b.repr x i • b i)) by
    rw [eq] at this
    simpa only [Module.Basis.constr_apply, Finsupp.sum, Rat.cast_sum,
      smul_eq_mul, Rat.cast_mul] using this
  apply tendsto_finsetSum
  intro i _
  rw [Rat.smul_def]
  exact tendsto_const_nhds.mul (hq i)

def turn (x : ℝ) := exp ((x : ℂ) * (2 * Real.pi * I))

theorem turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  rw [turn,ofReal_add,add_mul,exp_add]
  rfl

theorem turn_int (n : ℤ) : turn n = 1 := by
  rw [turn,ofReal_intCast,exp_int_mul_two_pi_mul_I]

theorem turn_eq {x y : ℝ} : turn x = turn y ↔ ∃ k : ℤ, x = y + k := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := exp_eq_exp_iff_exists_int.mp h
    refine ⟨k, ofReal_injective ?_⟩
    rw [ofReal_add,ofReal_intCast]
    apply mul_right_cancel₀ (show (2 * (Real.pi : ℂ) * I) ≠ 0 from
      mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
    rw [hk, add_mul]
  rintro ⟨k,rfl⟩
  rw [turn_add,turn_int,mul_one]

def phase (z : ℂ) := arg z / (2 * Real.pi)

theorem phase_turn {z : ℂ} (hz : ‖z‖ = 1) : turn (phase z) = z := by
  have h := norm_mul_exp_arg_mul_I z
  rw [hz,ofReal_one,one_mul] at h
  unfold turn phase
  rw [← mul_assoc, ← ofReal_ofNat (n := 2), ← ofReal_mul, ← ofReal_mul,
    div_mul_cancel₀ _ (by positivity)]
  exact h

def approx (f : ℝ →ₗ[ℚ] ℚ) (z : ℂ) := turn ((f (phase z) / f 1 : ℚ) : ℝ)

theorem approx_mul {f : ℝ →ₗ[ℚ] ℚ} (hf : f 1 ≠ 0) {x y : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : approx f (x*y) = approx f x * approx f y := by
  have hp : turn (phase (x*y)) = turn (phase x + phase y) := by
    rw [phase_turn (by rw [norm_mul,hx,hy,one_mul]),turn_add,phase_turn hx,phase_turn hy]
  obtain ⟨k,hk⟩ := turn_eq.mp hp
  unfold approx
  rw [← turn_add,turn_eq]
  refine ⟨k, ?_⟩
  have he : f (k : ℝ) = k * f 1 := by
    simpa only [zsmul_eq_mul,mul_one] using map_zsmul f k (1 : ℝ)
  rw [hk,map_add,map_add,he,add_div,add_div,mul_div_cancel_right₀ _ hf]
  push_cast
  rfl

theorem approx_tends {f : ℕ → ℝ →ₗ[ℚ] ℚ}
    (hf : ∀ x : ℝ, Tendsto (fun n => (f n x : ℝ)) atTop (𝓝 x))
    {x : ℂ} (hx : ‖x‖ = 1) :
    Tendsto (fun n => approx (f n) x) atTop (𝓝 x) := by
  have h := (((hf (phase x)).div (hf 1) one_ne_zero).ofReal.mul
    (tendsto_const_nhds (x := (2*(Real.pi:ℂ)*I)))).cexp
  rw [div_one,← turn, phase_turn hx] at h
  simpa only [approx,turn,Rat.cast_div,Pi.div_apply] using h

theorem injective (S : Finset ℂ) (hs : ∀ x ∈ S, ‖x‖ = 1) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 ≠ 0 ∧ Set.InjOn (approx f) S := by
  obtain ⟨f,hf⟩ := rational
  have hn : ∀ᶠ n in atTop, f n 1 ≠ 0 := by
    simpa using (hf 1).eventually_ne one_ne_zero
  have hall : ∀ᶠ n in atTop, ∀ x ∈ S, ∀ y ∈ S, approx (f n) x = approx (f n) y → x = y := by
    refine (eventually_all_finset S).mpr fun x hx => (eventually_all_finset S).mpr fun y hy => ?_
    by_cases hxy : x = y
    · exact Eventually.of_forall (fun _ _ => hxy)
    have he := ((approx_tends hf (hs x hx)).sub
      (approx_tends hf (hs y hy))).eventually_ne (sub_ne_zero.mpr hxy)
    exact he.mono fun _ h h' => False.elim (h (sub_eq_zero.mpr h'))
  obtain ⟨i,hi,hi'⟩ := (hn.and hall).exists
  exact ⟨f i,hi,fun _ hx _ hy => hi' _ hx _ hy⟩

theorem torsion (S : Finset ℂ) (f : ℝ →ₗ[ℚ] ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ S, approx f x ^ N = 1 := by
  let r := fun x => f (phase x) / f 1
  refine ⟨∏ x ∈ S, (r x).den, prod_pos (fun x _ => Rat.den_pos (r x)), fun x hx => ?_⟩
  have e : approx f x ^ (r x).den = 1 := by
    change turn ((r x : ℚ) : ℝ) ^ _ = _
    rw [turn,← exp_natCast_mul,← mul_assoc]
    have h := congrArg (fun y : ℚ => (y : ℝ)) (Rat.den_mul_eq_num (r x))
    push_cast at h
    rw [← ofReal_natCast, ← ofReal_mul, h, ofReal_intCast, exp_int_mul_two_pi_mul_I]
  obtain ⟨m,hm⟩ := dvd_prod_of_mem (fun y => (r y).den) hx
  rw [hm,pow_mul,e,one_pow]

theorem model (S : Finset ℂ) (hs : ∀ x ∈ S, ‖x‖ = 1) :
    ∃ N : ℕ, 0 < N ∧ ∃ f : ℂ → ℂ, Set.InjOn f S ∧
      (∀ x ∈ S, f x ^ N = 1) ∧
      (∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → f (x*y) = f x * f y) := by
  obtain ⟨f,hf,hi⟩ := injective S hs
  obtain ⟨N,hN,ht⟩ := torsion S f
  exact ⟨N,hN,approx f,hi,ht,fun _ _ => approx_mul hf⟩

end Approximation

end Directions
