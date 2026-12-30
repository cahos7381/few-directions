module

public import Addenda.Angles.AngleGridLift

/-!
# Rational representatives for arbitrary labelled configurations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleGrid

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}

variable {f g : ι → ℝ} {a : ι}

def ceilingSize (n : ℕ) := n*2^(n-1)

theorem ceilingSize_mono : Monotone ceilingSize := by
  intro i j h
  exact Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right h _))

theorem comparisons.inj (h : comparisons f g) (hf : Function.Injective f) :
    Function.Injective g := by
  intro i j he
  exact hf (le_antisymm ((h.order i j).mpr he.le) ((h.order j i).mpr he.ge))

theorem normalize_eq_zero (N : ℕ) (z : ι → ℤ) (h : z a=0) : fractions N z a=0 := by
  simp [fractions,h]

theorem transfer_index [Fintype ι] (a : ι) (f : ι → ℝ) :
    ∃ N : ℕ,0<N ∧ N≤ceilingSize (Fintype.card ι) ∧
      ∃ z : ι → ℤ,z a=0 ∧ comparisons f (fractions N z) := by
  obtain ⟨n,hn⟩ : ∃ n, Fintype.card ι=n+1 := by
    have := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨a⟩)
    exact ⟨Fintype.card ι-1,by omega⟩
  let e := Fintype.equivFinOfCardEq hn
  let p := e.trans (Equiv.swap (e a) 0)
  have hp : p a=0 := by simp [p]
  obtain ⟨N,hN,hb,z,hz,h⟩ := transfer (f ∘ p.symm)
  refine ⟨N,hN,by simpa [hn,ceilingSize] using hb,z ∘ p,by simp [hp,hz],?_⟩
  intro i j k l t ht
  simpa only [Function.comp_apply,Equiv.symm_apply_apply,fractions] using
    h (p i) (p j) (p k) (p l) t ht

theorem transfer_compress [Fintype ι] (a : ι) (f : ι → ℝ) (hd : ¬Function.Injective f) :
    ∃ N : ℕ,0<N ∧ N≤ceilingSize (Fintype.card ι-1) ∧
      ∃ z : ι → ℤ,z a=0 ∧ comparisons f (fractions N z) := by
  let p := Set.rangeFactorization f
  have hs : Function.Surjective p := by
    rintro ⟨x,i,rfl⟩
    exact ⟨i,rfl⟩
  have hi : ¬ Function.Injective p := fun h => hd fun _ _ he => h (Subtype.ext he)
  have hc := Fintype.card_lt_of_surjective_not_injective p hs hi
  obtain ⟨N,hN,hb,z,hz,h⟩ := transfer_index (p a) (fun i : Set.range f => i.val)
  refine ⟨N,hN,hb.trans (ceilingSize_mono (by omega)),z ∘ p,hz,?_⟩
  exact fun i j k l t ht => h (p i) (p j) (p k) (p l) t ht

theorem finite_model [Fintype ι] (hf : normalized a f) :
    ∃ N : ℕ,0<N ∧ N≤ceilingSize (Fintype.card ι) ∧
      ∃ z : ι → ℤ,normalized a (fractions N z) ∧ ordered f (fractions N z) := by
  obtain ⟨N,hN,hb,z,hz,h⟩ := transfer_index a f
  have hg := h.normal hf (normalize_eq_zero N z hz)
  exact ⟨N,hN,hb,z,hg,h.ordered hf hg⟩

end AngleGrid

end Directions
