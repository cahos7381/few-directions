/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Dyadic.DyadicPlan

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Transfer

namespace Dyadic

open Fibres Levels Label
open scoped Topology
variable {d n k s : ℕ} {x : Fin (d+1) → ℂ}

variable {P : Plan d n}

structure Regular (x : Fin (d+1) → ℂ) : Prop where
  nonzero : ∀ i,x i≠0
  distinct : Function.Injective (multiplier x)
  separate : Function.Injective fun j : ℕ => x 0 ^ j

theorem multiplier_inj (hn : ∀ i,axes x i ≠ 1) (hi : Function.Injective (axes x)) :
    Function.Injective (multiplier x) := by
  rintro (_|i) (_|j) he
  · rfl
  · exact (hn j he.symm).elim
  · exact (hn i he).elim
  exact congrArg some (hi he)

theorem regular (hi : AlgebraicIndependent ℚ x) : Regular x := by
  have hq := (axis_independence hi).1
  refine ⟨base_ne hi, multiplier_inj
    (fun i => (trans_infinite (hq.transcendental i)).ne_one) hq.injective,?_⟩
  intro i j he
  apply Int.ofNat_inj.mp
  apply Cyclic.inj_powers (base_ne hi 0) (trans_infinite (hi.transcendental 0))
  simpa only [zpow_natCast] using he

theorem Regular.nz (hr : Regular x) (l : Option (Fin d)) : ordinate x l≠0 :=
  prod_ne_zero_iff.mpr (fun i _ => hr.nonzero i.succ)

theorem Regular.ratio (hr : Regular x) (l : Option (Fin d)) :
    (anchor x).2/ordinate x l=multiplier x l := by
  cases l with
  | none => exact div_self (hr.nz none)
  | some i =>
    apply (div_eq_iff (hr.nz _)).mpr
    rw [mul_comm]
    exact (prod_erase_mul _ (axes x) (mem_univ i)).symm

theorem Regular.levels (hr : Regular x) : Function.Injective (ordinate x) := by
  intro i j he
  exact hr.distinct (by rw [←hr.ratio,←hr.ratio,he])

theorem Plan.card (P : Plan d n) (hr : Regular x) :
    (P.points x).card=n+2 := by
  have hn (j : Fin n) : (P.site x j).1≠0 := pow_ne_zero _ (hr.nonzero 0)
  have hi : Function.Injective (P.site x) :=
    fun _ _ he => Fin.ext (hr.separate (congrArg Prod.fst he))
  have hs : P.second x∉univ.image (P.site x) := by
    intro h
    obtain ⟨j,_,he⟩ := mem_image.mp h
    exact hn j (congrArg Prod.fst he)
  have hf : anchor x∉insert (P.second x) (univ.image (P.site x)) := by
    intro h
    rcases mem_insert.mp h with he|h
    · exact (show (none : Option (Fin d))≠some P.base by simp) (hr.levels (congrArg Prod.snd he))
    obtain ⟨j,_,he⟩ := mem_image.mp h
    exact hn j (congrArg Prod.fst he)
  rw [points,card_insert_of_notMem hf,card_insert_of_notMem hs,card_image_of_injective _ hi,
    card_univ,Fintype.card_fin]


end Dyadic

end Transfer

end ComplexGap

end Directions.Critical
