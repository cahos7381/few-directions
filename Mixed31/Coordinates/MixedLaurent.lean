/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.MixedCoordinates
public import Toric31.ToricGrowth

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Separating mixed Laurent coordinates. -/

namespace ComplexGap

namespace Mixed

open Label IntermediateField
open scoped Pointwise Topology

variable {L : Finset ℂ} {u : ℂ} {d f n m : ℕ} {q : Fin d → ℂ}
  {B : Finset (Grid (d+1))}

variable {K : IntermediateField ℚ ℂ}

theorem laurent_independent {ι : Type*} [Fintype ι] (hq : AlgebraicIndependent K q)
    {u : ι → Grid d} (hu : Function.Injective u) :
    LinearIndependent K (fun i => mono q (u i)) := by
  obtain ⟨N,hN⟩ := Finite.bddAbove_range
    (fun p : ι × Fin d => (u p.1 p.2).natAbs)
  have hh (i : ι) (j : Fin d) : (u i j).natAbs ≤ N := hN (Set.mem_range_self (i,j))
  let f : ι → Fin d → Fin (2*N+1) := fun i j =>
    ⟨(u i j + (N:ℤ)).toNat,by have := hh i j;omega⟩
  have hf : Function.Injective f := by
    intro i k he
    apply hu
    funext j
    have hj := congrArg Fin.val (congrFun he j)
    dsimp [f] at hj
    have := hh i j
    have := hh k j
    omega
  let a : Grid d := fun _ => N
  apply LinearIndependent.of_comp (LinearMap.mulRight K (mono q a))
  convert (MixedRank.word_independent hq (2*N)).comp f hf using 1
  funext i
  change mono q (u i) * mono q a = ∏ j, q j ^ (f i j : ℕ)
  rw [←Label.mono_add (hq.restrictScalars (algebraMap ℚ K).injective)]
  refine prod_congr rfl fun j _ => ?_
  rw [←zpow_natCast]
  congr 1
  simp only [Pi.add_apply,a,f]
  exact (Int.toNat_of_nonneg (by have := hh i j;omega)).symm


theorem laurent_separate (hq : AlgebraicIndependent K q) {a b : Grid d} (x : K)
    (he : mono q a=(x:ℂ)*mono q b) : a=b := by
  by_contra hn
  have hi : Function.Injective ![a,b] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hn]
  exact (linearIndependent_fin2.mp (laurent_independent hq hi)).2 x he.symm

theorem base_powers (hu : u≠0) (hi : Infinite u) :
    Function.Injective (fun a : ℤ => u^a) := by
  have hh {a b : ℤ} (h : a<b) : u^a≠u^b := by
    intro he
    apply hi (b-a).toNat (by omega)
    rw [←zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_sub₀ hu,he,
      div_self (zpow_ne_zero _ hu)]
  intro a b he
  exact le_antisymm (le_of_not_gt fun h => hh h he.symm) (le_of_not_gt fun h => hh h he)

theorem mono_cons (u : ℂ) (q : Fin d → ℂ) (a : Grid (d+1)) :
    mono (Fin.cons u q) a=u^(a 0)*mono q (fun i => a i.succ) := by
  unfold mono
  rw [Fin.prod_univ_succ]
  simp

theorem mono_axis_inj (hu : u≠0) (hi : Infinite u) (hq : AlgebraicIndependent ℚ⟮u⟯ q) :
    Function.Injective (mono (Fin.cons u q)) := by
  intro a b he
  rw [mono_cons,mono_cons] at he
  have hm := zpow_mem (mem_adjoin_simple_self ℚ u) (a 0)
  have hn := zpow_mem (mem_adjoin_simple_self ℚ u) (b 0)
  let z : ℚ⟮u⟯ := ⟨u^(b 0)/u^(a 0),div_mem hn hm⟩
  have ht : (fun i : Fin d => a i.succ)=(fun i => b i.succ) := by
    apply laurent_separate hq z
    rw [show (z:ℂ)=u^(b 0)/u^(a 0) from rfl,div_mul_eq_mul_div,eq_div_iff (zpow_ne_zero _ hu),
      mul_comm,he]
  rw [ht] at he
  have hn₀ := Toric.mono_nonzero (hq.restrictScalars (algebraMap ℚ ℚ⟮u⟯).injective)
    (fun i => b i.succ)
  funext i
  cases i using Fin.cases with
  | zero => exact base_powers hu hi (mul_right_cancel₀ hn₀ he)
  | succ i => exact congrFun ht i

end Mixed

end ComplexGap

end Directions.Critical
