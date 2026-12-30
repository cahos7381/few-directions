/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankRescale

/-!
# Diagram matching implies adjacency in the pre-hit rank
-/

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

namespace Diagram

def Matching (d : Diagram) : Prop :=
  ∀ ⦃x y z : ℤ⦄, x ≠ y → x ≠ z → d.hit x y = d.hit x z → y = z

def Motion (d : Diagram) : Prop :=
  ∀ j i, |d.rank j i-i| ≤ |j|+1

variable {d : Diagram} {x y z : ℤ}

theorem Matching.cliques (h : d.Matching) (j : ℤ) : Cliques (d.rank j) (d.rank (j+1)) := by
  intro x y z hxy hyz hxz
  have ha := (d.order (show j ≤ j+1 by omega) hxy.ne.symm).mp hxy.symm
  have hb := (d.order (show j ≤ j+1 by omega) hyz.ne).mp hyz
  exact (hxz (h hxy.ne.symm hyz.ne (by omega))).elim

theorem Matching.gap (h : d.Matching) (hne : x ≠ y)
    (hlt : d.rank (d.hit x y) x < d.rank (d.hit x y) y) :
    d.rank (d.hit x y) y - d.rank (d.hit x y) x ≤ 1 := by
  let j := d.hit x y
  have hj : j ≤ j+1 := by omega
  have hf := (d.order hj hne).mpr ⟨le_rfl,by omega⟩
  have hr : d.rank (j+1) y < d.rank (j+1) x := by
    rcases hf with hf|hf
    · exact hf.2
    exact (hlt.not_ge hf.1.le).elim
  by_contra! hn
  obtain ⟨z,hz⟩ := (d.bij j).2 (d.rank j x + 1)
  have hx : d.rank j x < d.rank j z := by omega
  have hy : d.rank j z < d.rank j y := by
    change 1 < d.rank j y-d.rank j x at hn
    omega
  have ht := (h.cliques j).between (d.bij _).1 hx hy hr
  have hne' : x ≠ z := ne_of_apply_ne _ hx.ne
  have hu := (d.order hj hne').mp (Or.inl ⟨hx,ht.2⟩)
  exact hy.ne' (congrArg (d.rank j) (h hne hne' (show j = d.hit x z by omega)))

theorem Matching.adjacent (h : d.Matching) (hne : x ≠ y) :
    |d.rank (d.hit x y) x - d.rank (d.hit x y) y| ≤ 1 := by
  rw [abs_le]
  rcases lt_or_gt_of_ne ((d.bij (d.hit x y)).1.ne hne) with hl|hl
  · have he := h.gap hne hl
    omega
  rw [d.hit_symm hne] at hl ⊢
  have he := h.gap hne.symm hl
  omega

def grid (d : Diagram) (h : d.Matching) : Tail.Grid ℤ where
  rank := d.rank
  hit := d.hit
  injective j := (d.bij j).1
  matching := fun hx hy hh => h hx hy hh
  adjacent := fun hne => h.adjacent hne

theorem Drifts.speed {v : ℤ → ℝ} (h : d.Drifts v) (hm : d.Motion) (i : ℤ) : |v i| ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => (d.rank n i:ℝ)/(n:ℝ)) atTop (𝓝 (v i)) := by
    simpa only [Function.comp_def,Int.cast_natCast] using
      (show Tendsto (fun j => (d.rank j i:ℝ)/(j:ℝ)) cofinite (𝓝 (v i)) from h i).comp
        (tendsto_natCast_atTop_atTop.mono_right atTop_le_cofinite)
  have hi := tendsto_one_div_atTop_nhds_zero_nat.const_mul (i:ℝ)
  have hh := (ht.sub hi).abs
  rw [mul_zero,sub_zero] at hh
  have he := tendsto_one_div_atTop_nhds_zero_nat.const_add (1:ℝ)
  rw [add_zero] at he
  apply le_of_tendsto_of_tendsto hh he
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← mul_div_assoc,mul_one,← sub_div,abs_div,abs_of_pos hn']
  apply (div_le_iff₀ hn').mpr
  rw [add_mul,one_mul,div_mul_cancel₀ _ hn'.ne']
  have hg := hm n i
  rw [abs_of_nonneg (Int.natCast_nonneg n)] at hg
  exact_mod_cast hg

end Diagram
end Directions.BandGap.Lift.Rank
