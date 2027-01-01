/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Specialization.LCPrincipal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Rays

/-! Avoid finitely many homogeneous hyperplanes in any prescribed open set. -/

variable {ι : Type} [Fintype ι]

def value (m : ι →₀ ℕ) (x : ι → ℝ) := ∑ i, (m i:ℝ)*x i

theorem continuous_value (m : ι →₀ ℕ) : Continuous (value m) := by
  unfold value
  fun_prop

def adjust (x : ι → ℝ) (i : ι) (t : ℝ) := fun j => x j + if i=j then t else 0

theorem perturb (m : ι →₀ ℕ) (x : ι → ℝ) (i : ι) (t : ℝ) :
    value m (adjust x i t) = value m x + (m i:ℝ)*t := by
  simp [value,adjust,mul_add,sum_add_distrib,mul_ite]

theorem improve {U : Set (ι → ℝ)} (ho : IsOpen U) (hn : U.Nonempty) {m n : ι →₀ ℕ}
    (hd : m≠n) : (U ∩ {x | value m x ≠ value n x}).Nonempty := by
  obtain ⟨x,hx⟩ := hn
  by_cases h : value m x=value n x
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp (show (m:ι → ℕ) ≠ n from fun h => hd (DFunLike.coe_injective h))
    have hc : Continuous (adjust x i) := by
      apply continuous_pi
      intro j
      by_cases he : i=j <;> simp [adjust,he] <;> fun_prop
    have hu : ∀ᶠ t in nhds (0:ℝ), adjust x i t ∈ U :=
      hc.continuousAt.eventually (ho.eventually_mem (by rw [show adjust x i 0=x by funext;simp [adjust]];exact hx))
    obtain ⟨t,ht,hm⟩ := ((hu.filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))).and
      self_mem_nhdsWithin).exists
    refine ⟨_,ht,?_⟩
    change value m (adjust x i t) ≠ value n (adjust x i t)
    rw [perturb,perturb,h,ne_eq,add_right_inj]
    exact fun he => hi (Nat.cast_injective (mul_right_cancel₀ (ne_of_gt (show 0<t from hm)) he))
  exact ⟨x,hx,h⟩

end Rays

end ComplexGap

end Directions.Critical
