/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenArmCount

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace ShortAsym

theorem kite_fixed (hF : (triangle g).image F = triangle g) : F (-I) = -I := by
  have h₀ := (tri_good g_pos).fixed_zero (zero_lt_one.trans g_pos) hF
  have hs : ∑ z ∈ tri g, z = (2-g) • (-I) := by
    rw [tri,sum_insert,sum_insert,sum_singleton]
    · rw [sub_smul,one_smul,sub_smul,two_smul,smul_neg]
      abel
    · simp [Complex.ext_iff]
    norm_num [Complex.ext_iff]
  have hh := (tri_good g_pos).fixes_sum g_pos hF
  rw [hs,fixed_smul h₀] at hh
  exact smul_right_injective ℂ (sub_ne_zero.mpr golden.2.1.ne') hh

theorem kite_orbits : orbitCount (triangle g)=5 := by
  let F := changeAxes (-1) 0 (g-1) 1 0 0 (by norm_num)
  have h₀ : F 0=0 := by apply Complex.ext <;> simp [F]
  have h₁ : F 1=(g-1) • I-1 := by apply Complex.ext <;> simp [F]
  have h₂ : F (-I) = -I := by apply Complex.ext <;> simp [F]
  have h₃ : F ((g-1) • I-1) = 1 := by apply Complex.ext <;> simp [F]
  have hm : (tri g).image F = tri g := by
    rw [tri,image_insert,image_insert,image_singleton,h₁,h₂,h₃]
    ext z
    simp only [mem_insert,mem_singleton]
    tauto
  let f := pointOrbit (triangle g)
  have h₄ : f 1=f ((g-1) • I-1) := orbit_of_map h₀ hm h₁ g
  have h₅ : f (-I) ≠ f 1 := orbit_of_fix (fun _ he => kite_fixed he)
    (by simp [Complex.ext_iff])
  have hc : ((tri g).image f).card = 2 := by
    rw [tri,image_insert,image_insert,image_singleton,←h₄,insert_comm,
      insert_eq_of_mem (mem_singleton_self _),card_insert_of_notMem,card_singleton]
    exact fun hh => h₅ (mem_singleton.mp hh)
  rw [triangle,(tri_good g_pos).orbit_count g_pos]
  exact congrArg (fun n => 2*n+1) hc

theorem spike_fixed (hF : (spike r).image F = spike r) : F 1 = 1 := by
  have h₀ := (thorn_good r_pos).fixed_zero (zero_lt_one.trans r_pos) hF
  have hs : ∑ z ∈ thorn r, z = (3:ℝ) • (1:ℂ) := by
    rw [thorn,sum_insert,sum_insert,sum_insert,sum_singleton]
    · apply Complex.ext <;> simp;ring
    all_goals simp [Complex.ext_iff]
    all_goals repeat' first | intro h | linarith [r_pos]
  have hh := (thorn_good r_pos).fixes_sum r_pos hF
  rw [hs,fixed_smul h₀] at hh
  exact smul_right_injective ℂ (by norm_num : (3:ℝ) ≠ 0) hh

theorem spike_fixed' (hF : (spike r).image F = spike r) :
    F ((r+2) • (1:ℂ)) = (r+2) • (1:ℂ) := by
  rw [fixed_smul ((thorn_good r_pos).fixed_zero (zero_lt_one.trans r_pos) hF),
    spike_fixed hF]

theorem spike_orbits : orbitCount (spike r)=7 := by
  let F := changeAxes 1 r 0 (-1) 0 0 (by norm_num)
  have h₀ : F 0=0 := by apply Complex.ext <;> simp [F]
  have h₁ : F 1=1 := by apply Complex.ext <;> simp [F]
  have h₂ : F (-I) = I-r • (1:ℂ) := by apply Complex.ext <;> simp [F]
  have h₃ : F (I-r • (1:ℂ)) = -I := by apply Complex.ext <;> simp [F]
  have h₄ : F ((r+2) • (1:ℂ)) = (r+2) • (1:ℂ) := by rw [fixed_smul h₀,h₁]
  have hm : (thorn r).image F = thorn r := by
    rw [thorn,image_insert,image_insert,image_insert,image_singleton,h₁,h₂,h₃,h₄]
    ext z
    simp only [mem_insert,mem_singleton]
    tauto
  let f := pointOrbit (spike r)
  have he : f (-I)=f (I-r • (1:ℂ)) := orbit_of_map h₀ hm h₂ r
  have ha : f 1 ≠ f (-I) := orbit_of_fix (fun _ h => spike_fixed h)
    (by simp [Complex.ext_iff])
  have hb : f 1 ≠ f ((r+2) • (1:ℂ)) := orbit_of_fix (fun _ h => spike_fixed h)
    (by simp [Complex.ext_iff];linarith [r_pos])
  have hd : f ((r+2) • (1:ℂ)) ≠ f (-I) := orbit_of_fix (fun _ h => spike_fixed' h)
    (by simp [Complex.ext_iff])
  have hc : ((thorn r).image f).card = 3 := by
    rw [thorn,image_insert,image_insert,image_insert,image_singleton,←he,insert_idem,
      card_insert_of_notMem,card_insert_of_notMem,card_singleton]
    · exact fun hh => hd (mem_singleton.mp hh).symm
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨ha,hb⟩
  rw [spike,(thorn_good r_pos).orbit_count r_pos]
  exact congrArg (fun n => 2*n+1) hc

end ShortAsym

end Directions.Critical
