/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Dobrowolski.DBEstimate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField


theorem dob_degree_one {q : ℂ} (hi : IsIntegral ℤ q) :
    (1:ℝ) ≤ ((minpoly ℤ q).natDegree:ℝ) := by
  exact_mod_cast minpoly.natDegree_pos hi

theorem dob_log_nonneg {q : ℂ} (hi : IsIntegral ℤ q) : 0 ≤ Real.log (mass q) := by
  let := adjoin.finiteDimensional (hi.tower_top (A:=ℚ))
  rw [←Dob.height_gen hi]
  exact Dob.height_nonneg _

/-- A finite Dobrowolski inequality with free parameters. The prime
count hypothesis allows for every prime at which the degree drops. -/
theorem dob_raw (q : ℂ) (hne : q≠0) (hn : ∀ n : ℕ, 0<n → q^n≠1) (hi : IsIntegral ℤ q)
    (k : ℕ) (hk : 2≤k) (T : ℕ)
    (hT : (k:ℝ)^2 + k + Real.log ((minpoly ℤ q).natDegree:ℝ)/Real.log 2 ≤ Nat.primeCounting T) :
    let d := ((minpoly ℤ q).natDegree:ℝ)
    let s := (k:ℝ)^2
    let t := (k:ℝ)+s
    k*s*Real.log k ≤ 2*t*(k+s*T)*Real.log (mass q) + t + 2*s*Real.log (d*t) := by
  let := adjoin.finiteDimensional (hi.tower_top (A:=ℚ))
  let α := AdjoinSimple.gen ℚ q
  have hmap : algebraMap ℚ⟮q⟯ ℂ α=q := AdjoinSimple.algebraMap_gen ..
  have hα : α≠0 := fun he => hne (hmap.symm.trans (by rw [he,map_zero]))
  have hi' : IsIntegral ℤ α := (isIntegral_algebraMap_iff (B:=ℂ)).mp (by rwa [hmap])
  have hn' (n : ℕ) (hp : 0<n) : α^n≠1 := by
    intro he
    apply hn n hp
    rw [←hmap,←map_pow,he,map_one]
  have hd : Module.finrank ℚ ℚ⟮q⟯ = (minpoly ℤ q).natDegree := by
    rw [←degree_eq hi,AlgHom.card]
  rw [←hd] at hT
  have hh := Dob.estimate hi' hα hn' (Dob.good_generator q hi) hk hT
  rwa [show Dob.height α = Real.log (mass q) from Dob.height_gen hi,hd] at hh

end ComplexGap


end Directions.Critical
