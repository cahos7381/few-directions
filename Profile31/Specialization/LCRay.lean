/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Specialization.LCRationals

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! Any open box in logarithmic coordinates contains a rational ray
separating the finitely many exponents in the support. -/

open Rays

theorem rational_ray {d : ℕ} (s : Finset (Option (Fin d) →₀ ℕ))
    {U : Set (Option (Fin d) → ℝ)} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ (l : ℝ) (a : Option (Fin d) → ℤ), 0<l ∧ a none≠0 ∧ (fun i => (a i:ℝ)*l)∈U ∧
    Set.InjOn (fun m : Option (Fin d) →₀ ℕ => ∑ i, (m i:ℂ)*(a i:ℂ)) ↑s := by
  let t : Option (Fin d) →₀ ℕ := Finsupp.single none 1
  let V := {x | Rays.value t x ≠ Rays.value 0 x}
  have hv : IsOpen V := isOpen_ne_fun (continuous_value _) (continuous_value _)
  have hs : (U ∩ V).Nonempty := improve ho hn (show t≠0 by simp [t])
  obtain ⟨r,⟨hr,ht⟩,hi⟩ := avoid (ho.inter hv) hs s.offDiag
    (fun _ h => (mem_offDiag.mp h).2.2)
  obtain ⟨l,a,hl,ha⟩ := Rays.clear r
  have he : (fun i => (a i:ℝ)*l) = (fun i => (r i:ℝ)) := funext ha
  refine ⟨l,a,hl,?_,by rwa [he],?_⟩
  · change Rays.value t _ ≠ Rays.value 0 _ at ht
    have h : (r none:ℝ) ≠ 0 := by simpa [Rays.value,t,Finsupp.single_apply] using ht
    exact fun he => h (by rw [←ha,he,Int.cast_zero,zero_mul])
  intro m hm n hn heq
  by_contra he'
  have hv := hi (m,n) (mem_offDiag.mpr ⟨hm,hn,he'⟩)
  apply hv
  dsimp only [Rays.value]
  simp_rw [←ha,←mul_assoc,←sum_mul]
  apply congrArg (· * l)
  apply Complex.ofReal_injective
  push_cast
  exact heq

end ComplexGap

end Directions.Critical
