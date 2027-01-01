/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Entropy.MixedInfo

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed

/-! Sum over an arbitrary finite set of positions in one integral
filtration. Gaps between the selected scales may be arbitrarily large. -/

open Fibres Real

theorem variation_from {g : ℤ → ℝ} (h : Antitone g) (hn : ∀ i, 0≤g i)
    (S : Finset ℤ) (a : ℤ) (hs : ∀ i∈S, a ≤ i) :
    ∑ i∈S, (g i-g (i+1)) ≤ g a := by
  induction S using Finset.induction_on_min generalizing a with
  | empty => rw [sum_empty];exact hn _
  | insert i S hi ih =>
    have hm : i∉S := fun hh => (hi i hh).false
    have hu := ih (i+1) (fun j hj => by have := hi j hj;omega)
    rw [sum_insert hm]
    exact (add_le_add_right hu _).trans ((sub_add_cancel ..).le.trans
      (h (hs _ (mem_insert_self ..))))

theorem variation {g : ℤ → ℝ} {c : ℝ} (h : Antitone g)
    (hn : ∀ i, 0≤g i) (hu : ∀ i, g i≤c) (S : Finset ℤ) (m : ℕ) :
    ∑ i∈S, (g i-g (i+m)) ≤ (m:ℝ)*c := by
  have he (i : ℤ) : g i-g (i+m) = ∑ j∈range m, (g (i+j)-g (i+j+1)) := by
    simpa only [Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one,add_assoc] using
      (sum_range_sub' (fun j => g (i+(j:ℕ))) m).symm
  simp_rw [he]
  rw [sum_comm,show (m:ℝ)*c=∑ _j∈range m, c by simp]
  refine sum_le_sum fun j _ => ?_
  by_cases hs : S.Nonempty
  · let f : ℤ → ℝ := fun i => g (i+j)
    have hf : Antitone f := fun _ _ h' => h (add_le_add_left h' _)
    have hv := variation_from hf (fun _ => hn _) S (S.min' hs) (fun _ h' => min'_le _ _ h')
    simpa only [f,add_right_comm _ (1:ℤ)] using hv.trans (hu _)
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
  exact (hn 0).trans (hu _)

variable {A : Finset ℂ} {b : ℕ} {x : ℂ}

theorem zpow_chain_le (hb : 2≤b) (t : ℂ) {i j : ℤ} (h : i≤j) :
    chain ((b:ℂ)^j*t) ≤ chain ((b:ℂ)^i*t) := by
  let k := (j-i).toNat
  have he : j=(k:ℤ)+i := by unfold k;omega
  rw [he,zpow_add₀ (by positivity),zpow_natCast,mul_assoc]
  simpa only [Nat.cast_pow] using chain_nested (b^k) ((b:ℂ)^i*t)

theorem zpow_line (b : ℕ) (t : ℂ) (i : ℤ) :
    chain ((b:ℂ)^i*t) ≤ Label.line t := by
  apply AddSubgroup.zmultiples_le.mpr
  change (b:ℂ)^i*t∈Submodule.span ℚ ({t} : Set ℂ)
  exact Submodule.mem_span_singleton.mpr ⟨(b:ℚ)^i,by rw [Rat.smul_def,Rat.cast_zpow,
    Rat.cast_natCast]⟩

theorem block_capacity (hb : 2≤b) (hx : x∈A) (t : ℂ) (S : Finset ℤ) (m : ℕ) :
    ∑ i∈S, block A b m ((b:ℂ)^i*t) x ≤ (m:ℝ)*log (size A (Label.line t) x) := by
  let g (i : ℤ) := log (size A (chain ((b:ℂ)^i*t)) x)
  have hm : Antitone g := fun _ _ h =>
    log_le_log (size_pos _ hx) (size_subgroup (zpow_chain_le hb t h) _ _)
  have hn : ∀ i, 0≤g i := fun _ => log_nonneg (size_one _ hx)
  have hu : ∀ i, g i≤log (size A (Label.line t) x) :=
    fun _ => log_le_log (size_pos _ hx) (size_subgroup (zpow_line _ _ _) _ _)
  refine le_trans (le_of_eq ?_) (variation hm hn hu S m)
  refine sum_congr rfl fun i _ => ?_
  dsimp only [block,g]
  rw [add_comm i,zpow_add₀ (by positivity),zpow_natCast,mul_assoc]

end Directions.Critical.ComplexGap.Mixed
