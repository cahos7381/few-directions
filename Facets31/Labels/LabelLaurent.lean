/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelDeficit

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

open Fibres Real
variable {A B : Finset ℂ} {H J : AddSubgroup ℂ} {x y t a b : ℂ} {e m n d r : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}

abbrev Grid (d : ℕ) := Fin d → ℤ
def mono (q : Fin d → ℂ) (a : Grid d) := ∏ i, (q i)^(a i)
def unit (i : Fin d) : Grid d := Pi.single i 1

theorem base_ne (hq : AlgebraicIndependent ℚ q) (i : Fin d) : q i≠0 :=
  (hq.transcendental i).ne_zero

theorem mono_add (hq : AlgebraicIndependent ℚ q) (a b : Grid d) :
    mono q (a+b) = mono q a * mono q b := by
  simp only [mono,Pi.add_apply,zpow_add₀ (base_ne hq _),prod_mul_distrib]

theorem mono_step (hq : AlgebraicIndependent ℚ q) (a : Grid d) (i : Fin d) :
    mono q (a+unit i)=q i*mono q a := by
  rw [mono_add hq,mul_comm]
  congr 1
  unfold mono unit
  rw [prod_eq_single i]
  · simp
  · intro j _ h; simp [h]
  simp

theorem independent {ι : Type*} [Fintype ι] (hq : AlgebraicIndependent ℚ q)
    {u : ι → Grid d} (hu : Function.Injective u) :
    LinearIndependent ℚ (fun i => mono q (u i)) := by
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
  apply LinearIndependent.of_comp (LinearMap.mulRight ℚ (mono q a))
  convert (Dimension.word_independent hq (2*N)).comp f hf using 1
  funext i
  change mono q (u i) * mono q a = ∏ j, q j ^ (f i j : ℕ)
  rw [←mono_add hq]
  refine prod_congr rfl fun j _ => ?_
  rw [←zpow_natCast]
  congr 1
  simp only [Pi.add_apply,a,f]
  exact (Int.toNat_of_nonneg (by have := hh i j;omega)).symm


end Label

end ComplexGap

end Directions.Critical
