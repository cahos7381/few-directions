/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Boundary.MNZone
public import Mixed31.Local.MLocAxes
public import Mixed31.Entropy.MixedCapacity

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! The vertical scale is monotone, with the full K-line as an
upper bound. Complementing the log counts puts them in the decreasing
order used by the finite variation lemma. -/

open Real
open scoped Pointwise
variable {K : IntermediateField ℚ ℂ} {ρ σ : ℝ} {D c m : ℕ} {A B T : Finset ℂ}
  {u x y t a : ℂ} {S W : Set ℂ}

theorem num_le_line (h : Cover K u ρ D c m T) (hu : u≠0) (hk : u∈K)
    (ht : t≠0) (A : Finset ℂ) (x : ℂ) (i : ℤ) :
    num A h.S (u^i*t) x ≤ Fibres.size A (kLine K t) x := by
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro y hy
  obtain ⟨hy,hz⟩ := mem_zone.mp hy
  refine Fibres.member.mpr ⟨hy,Submodule.mem_span_singleton.mpr ?_⟩
  refine ⟨(⟨(y-x)/(u^i*t)*u^i,mul_mem (h.small _ hz) (zpow_mem hk _)⟩ : K),?_⟩
  change (y-x)/(u^i*t)*u^i*t=y-x
  rw [mul_assoc,div_mul_cancel₀ _ (mul_ne_zero (zpow_ne_zero _ hu) ht)]

theorem num_zpow (h : Cover K u ρ D c m T) (hu : u≠0) (A : Finset ℂ)
    (x t : ℂ) {i j : ℤ} (hij : i≤j) :
    num A h.S (u^i*t) x ≤ num A h.S (u^j*t) x := by
  let k := (j-i).toNat
  have he : j=(k:ℤ)+i := by unfold k;omega
  rw [he,zpow_add₀ hu,zpow_natCast,mul_assoc]
  exact num_power h.nested A (u^i*t) x k

theorem gain_capacity (h : Cover K u ρ D c m T) (hu : u≠0) (hk : u∈K)
    (ht : t≠0) (hx : x∈A) (I : Finset ℤ) :
    ∑ i∈I, gain A h.S u m (u^i*t) x ≤ (m:ℝ)*log (Fibres.size A (kLine K t) x) := by
  let cap := log (Fibres.size A (kLine K t) x)
  let g (i : ℤ) := cap-log (num A h.S (u^i*t) x)
  have hm : Antitone g := fun _ _ he =>
    sub_le_sub_left (log_le_log (num_pos h.zero _ hx) (num_zpow h hu A x t he)) _
  have hn : ∀ i, 0≤g i := fun i =>
    sub_nonneg.mpr (log_le_log (num_pos h.zero _ hx) (num_le_line h hu hk ht A x i))
  have hc : ∀ i, g i≤cap :=
    fun _ => sub_le_self _ (log_nonneg (num_one h.zero _ hx))
  refine le_trans (le_of_eq ?_) (variation hm hn hc I m)
  refine sum_congr rfl fun i _ => ?_
  dsimp only [gain,g]
  rw [add_comm i,zpow_add₀ hu,zpow_natCast,mul_assoc]
  ring

end Directions.Critical.ComplexGap.Mixed.Neigh
