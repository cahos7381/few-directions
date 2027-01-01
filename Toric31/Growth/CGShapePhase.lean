/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Growth.CGShape
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Cyclotomic compression of a full set of phases. -/

namespace ComplexGap

namespace Shape

open Wulff
open scoped Topology

open Polynomial Algebraic

variable {f : ℕ} {x y : ℂ}

def phases (f : ℕ) := nthRootsFinset f (1:ℂ)

theorem phase_card (hf : 0<f) : (phases f).card=f :=
  (Complex.isPrimitiveRoot_exp f hf.ne').card_nthRootsFinset

theorem phase_iff (hf : 0<f) : x∈phases f ↔ x^f=1 :=
  mem_nthRootsFinset hf 1

theorem phase_ne (hf : 0<f) (hx : x∈phases f) : x≠0 := by
  intro he
  rw [phase_iff hf,he,zero_pow hf.ne'] at hx
  exact zero_ne_one hx

theorem div_phase (hf : 0<f) (hx : x∈phases f) (hy : y∈phases f) : x/y∈phases f := by
  rw [phase_iff hf,div_pow,(phase_iff hf).mp hx,(phase_iff hf).mp hy,div_one]

theorem one_phase (hf : 0<f) : 1∈phases f := (phase_iff hf).mpr (one_pow f)

theorem phase_span (hf : 0<f) (h : IsPrimitiveRoot x f) (hy : y∈phases f) :
    y∈Submodule.span ℤ (↑((range f.totient).image fun i => x^i) : Set ℂ) := by
  have : NeZero f := ⟨hf.ne'⟩
  let P := cyclotomic f ℤ
  have hz : aeval x P=0 := by
    rw [aeval_def,←eval_map,show P=cyclotomic f ℤ from rfl,map_cyclotomic]
    exact isRoot_cyclotomic_iff.mpr h
  have hn : P≠1 := by
    intro he
    rw [he,map_one] at hz
    exact one_ne_zero hz
  obtain ⟨i,_,rfl⟩ := h.eq_pow_of_pow_eq_one ((phase_iff hf).mp hy)
  have he := congrArg (aeval x) (modByMonic_add_div (X^i) P)
  rw [map_add,map_mul,hz,zero_mul,add_zero,map_pow,aeval_X] at he
  have hd := natDegree_modByMonic_lt (X^i) (cyclotomic.monic f ℤ) hn
  rw [natDegree_cyclotomic] at hd
  rw [←he,aeval_eq_sum_range]
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact mem_image_of_mem _ (mem_range.mpr ((Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt hd))

theorem phase_words (hf : 0<f) :
    ∃ P : Finset ℂ, P.card≤f.totient ∧ ∃ c : ℕ, 1≤c ∧ ∀ x∈phases f, Word P x c := by
  let z := Complex.exp (2*Real.pi*Complex.I / f)
  have hz : IsPrimitiveRoot z f := Complex.isPrimitiveRoot_exp f hf.ne'
  let P := (range f.totient).image (fun i => z^i)
  refine ⟨P,card_image_le.trans (by rw [card_range]),Word.uniform ?_⟩
  intro x hx
  simpa only [mul_one] using Word.of_span_mul (q:=1) (P:=P) (phase_span hf hz hx)
    (fun b hb => by simpa only [mul_one] using hb)

end Shape

end ComplexGap

end Directions.Critical
