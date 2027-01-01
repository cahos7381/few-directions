/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TVMinimal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Module
open scoped Pointwise Topology

open Spike
variable {d n m N : ℕ} {B : Finset (Grid d)} {i : Fin d} {x y : Grid d}

theorem std_generates (hb : standard d ⊆ B) :
    AddSubgroup.closure (B : Set (Grid d)) = ⊤ := by
  let U := AddSubgroup.closure (B : Set (Grid d))
  apply top_unique
  intro x _
  change x ∈ U
  have he : ∑ j, x j • unit j = x := by
    have h (j : Fin d) : x j • unit j = Pi.single j (x j) := by
      funext k
      by_cases hc : k=j
      · subst k; simp [unit]
      simp [unit,hc]
    simp_rw [h]
    exact univ_sum_single x
  rw [←he]
  exact U.sum_mem fun j _ => U.zsmul_mem (AddSubgroup.subset_closure (hb (step j))) _

theorem possible (h₀ : 0∈B) (hg : AddSubgroup.closure (B : Set (Grid d)) = ⊤)
    (ht : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 ((N:ℝ)/d.factorial))) :
    (N=1 ∧ B.card=d+1) ∨ (d+2 ≤ B.card ∧ B.card ≤ d+N) := by
  have hc := dimension_card h₀ hg
  have hu := height_bound h₀ hg ht
  rw [div_mul_cancel₀ _ (by positivity)] at hu
  have hb : B.card ≤ d+N := by exact_mod_cast hu
  by_cases he : B.card=d+1
  · have hi := tendsto_nhds_unique ht (minimal_growth h₀ hg he)
    have hh := (div_left_inj₀ (by positivity : (d.factorial:ℝ)≠0)).mp hi
    exact Or.inl ⟨by exact_mod_cast hh,he⟩
  exact Or.inr ⟨by omega,hb⟩

theorem supports (i : Fin d) (hm : d+2≤m) (hu : m≤d+N) :
    ∃ B : Finset (Grid d), spike i N ⊆ B ∧ B ⊆ along i N ∧ B.card=m := by
  have hl : (spike i N).card ≤ m := by
    have hb : (standard d).card=d+1 := by
      simpa only [one_smul,show 1+d=d+1 by omega,Nat.choose_succ_self_right] using
        Spike.count 1 d
    exact (card_insert_le (N • unit i) (standard d)).trans (by omega)
  exact exists_subsuperset_card_eq (spike_sub i N) hl (by rw [along_card i (by omega)];exact hu)

end Toric.Volume

end ComplexGap


end Directions.Critical
