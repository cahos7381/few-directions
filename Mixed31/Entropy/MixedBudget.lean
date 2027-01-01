/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Entropy.MixedCapacity
public import Mixed31.Entropy.MixedLoss
public import Mixed31.Entropy.MixedTransport

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed

/-! Group the lattice by all coordinates except the integer base.
The variation bound removes this coordinate and a rational-line
entropy estimate handles all remaining independent directions. -/

open Fibres Real

variable {d r b : ℕ} {A : Finset ℂ} {x : ℂ} {q : Fin d → ℂ} {v : Fin r → ℂ}

def dropBase (n : Label.Grid (d+1)) : Label.Grid d := fun i => n i.succ

theorem mono_split (b : ℕ) (q : Fin d → ℂ) (n : Label.Grid (d+1)) :
    Label.mono (factors b q) n = (b:ℂ)^(n 0) * Label.mono q (dropBase n) := by
  rw [Label.mono,Fin.prod_univ_succ]
  simp only [factors,Fin.cons_zero,Fin.cons_succ,Label.mono,dropBase]

theorem mono_fiber (b : ℕ) (q : Fin d → ℂ) {n : Label.Grid (d+1)}
    {u : Label.Grid d} (hu : dropBase n=u) (z : Label.Grid (d+1)) (a : ℂ) :
    Label.mono (factors b q) (n-z)*a =
      (b:ℂ)^(n 0-z 0)*(Label.mono q (u-dropBase z)*a) := by
  rw [mono_split,←hu,mul_assoc]
  rfl

def slice (U : Finset (Label.Grid (d+1))) (u : Label.Grid d) :=
  U.filter fun n => dropBase n=u

theorem index_inj (U : Finset (Label.Grid (d+1))) (u : Label.Grid d) (z : Label.Grid (d+1)) :
    Set.InjOn (fun n : Label.Grid (d+1) => n 0-z 0) ↑(slice U u) := by
  intro i hi j hj he
  have hh : dropBase i=dropBase j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  funext k
  exact Fin.cases (sub_left_inj.mp he) (fun l => congrFun hh l) k

theorem slice_capacity (hb : 2≤b) (hx : x∈A) (q : Fin d → ℂ) (a : ℂ)
    (U : Finset (Label.Grid (d+1))) (u : Label.Grid d) (z : Label.Grid (d+1)) (m : ℕ) :
    ∑ n∈slice U u, block A b m (Label.mono (factors b q) (n-z)*a) x ≤
      (m:ℝ)*log (size A (Label.line (Label.mono q (u-dropBase z)*a)) x) := by
  have hu := block_capacity hb hx (Label.mono q (u-dropBase z)*a)
    ((slice U u).image fun n => n 0-z 0) m
  rw [sum_image (index_inj U u z)] at hu
  refine le_trans (le_of_eq (sum_congr rfl fun n hn => ?_)) hu
  rw [mono_fiber b q (mem_filter.mp hn).2]

theorem slice_info (hb : 2≤b) (hx : x∈A) (q : Fin d → ℂ) (v : Fin r → ℂ)
    (U : Finset (Label.Grid (d+1))) (u : Label.Grid d) (z : Label.Grid (d+1)) (m : ℕ) :
    ∑ n∈slice U u, info b m q v A (n-z) x ≤
      (m:ℝ)*Label.info q v A (u-dropBase z) x := by
  unfold info Label.info
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun _ _ => slice_capacity hb hx q _ U u z m

theorem budget (hb : 2≤b) (hi : AlgebraicIndependent ℚ q)
    (hv : LinearIndependent (Label.field q) v) (A : Finset ℂ)
    (U : Finset (Label.Grid (d+1))) (z : Label.Grid (d+1)) (m : ℕ) :
    ∑ n∈U, ∑ x∈A, info b m q v A (n-z) x ≤ (m:ℝ)*(A.card:ℝ)*log A.card := by
  have hu := Label.budget hi hv A (U.image dropBase) (dropBase z)
  have hm : ∀ n∈U, dropBase n∈U.image dropBase := fun _ hn => mem_image_of_mem _ hn
  rw [mul_assoc,←sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun _ hx => slice_info hb hx q v U u z m

end Directions.Critical.ComplexGap.Mixed
