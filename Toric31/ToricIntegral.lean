/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.ToricLimit
public import Mathlib.Algebra.Group.ForwardDiff

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric

open Label
variable {L : Finset ℂ} {d f : ℕ} {q : Fin d → ℂ} {B : Finset (Grid d)}


open Fibres Levels
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {k r : ℕ} {v : Fin r → ℂ} {κ a : ℝ}

open Real Label.General
open scoped Pointwise Topology
variable {g : Fin d → ℂ}

open Polynomial

theorem integral_diff {P : ℝ[X]} {u : ℕ → ℕ}
    (hp : ∀ᶠ n : ℕ in atTop, (u n:ℝ)=P.eval (n:ℝ)) :
    ∃ t : ℤ, P.leadingCoeff*P.natDegree.factorial=(t:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  have hh (i n : ℕ) (hn : N≤n) :
      ∃ t : ℤ, (fwdDiff (1:ℝ))^[i] P.eval (n:ℝ)=(t:ℝ) := by
    induction i generalizing n with
    | zero =>
      refine ⟨↑(u n),?_⟩
      rw [Int.cast_natCast,Function.iterate_zero_apply,hN n hn]
    | succ i ih =>
      obtain ⟨a,ha⟩ := ih (n+1) (by omega)
      obtain ⟨b,hb⟩ := ih n hn
      refine ⟨a-b,?_⟩
      rw [Function.iterate_succ_apply',fwdDiff,←Nat.cast_succ,ha,hb,Int.cast_sub]
  obtain ⟨t,ht⟩ := hh P.natDegree N le_rfl
  rw [P.fwdDiff_iter_degree_eq_factorial,Pi.smul_apply,Pi.natCast_apply,smul_eq_mul] at ht
  exact ⟨t,ht⟩

theorem integral_limit {u : ℕ → ℕ} (hκ : 0<κ)
    (ht : Tendsto (fun n : ℕ => (u n:ℝ)/(n:ℝ)^d) atTop (𝓝 κ))
    (hp : ∃ P : ℝ[X], ∀ᶠ n : ℕ in atTop, (u n:ℝ)=P.eval (n:ℝ)) :
    ∃ t : ℕ, 0<t ∧ κ*d.factorial=(t:ℝ) := by
  obtain ⟨P,hp⟩ := hp
  have hu : Tendsto (fun n : ℕ => (u n:ℝ)/(n:ℝ)^P.natDegree) atTop (𝓝 P.leadingCoeff) :=
    (Khovanskii.leading P).congr' (hp.mono fun n hn => by rw [←hn])
  have hn : P≠0 := by
    intro h
    have hh : Tendsto (fun n : ℕ => (u n:ℝ)/(n:ℝ)^d) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hp] with n hi
      rw [hi,h,eval_zero,zero_div]
    exact hκ.ne' (tendsto_nhds_unique ht hh)
  rcases lt_trichotomy P.natDegree d with h|rfl|h
  · exact (hκ.ne' (tendsto_nhds_unique ht (Khovanskii.lower_powers hu h))).elim
  · obtain rfl := tendsto_nhds_unique ht hu
    obtain ⟨t,he⟩ := integral_diff hp
    have hh : 0<(t:ℝ) := he ▸ mul_pos hκ (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have ht' : 0<t := by exact_mod_cast hh
    refine ⟨t.toNat,by omega,?_⟩
    rw [he,←Int.cast_natCast,Int.toNat_of_nonneg ht'.le]
  exact (leadingCoeff_ne_zero.mpr hn (tendsto_nhds_unique hu (Khovanskii.lower_powers ht h))).elim


end Toric

end ComplexGap

end Directions.Critical
