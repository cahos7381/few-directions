/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuMaxGraph

/-!
# The full torsion intersection, without a prescribed order
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion
open scoped ComplexConjugate

variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {F G : Form} {h m : ℕ}

/-- Torsion on the source whose image is torsion. This permits any
orders on the two sides, independently. -/
def torsion (F : Form) : Set ℂ :=
  {z | (∃ h : ℕ, 0 < h ∧ z^h = 1) ∧ ∃ w : ℂ, (∃ k : ℕ, 0 < k ∧ w^k = 1) ∧ F.Holds z w}

theorem common_order {U : Finset ℂ} (hu : (U : Set ℂ) ⊆ torsion F) :
    ∃ h : ℕ, 0 < h ∧ U ⊆ dom F h := by
  have he (i : U) : ∃ k : ℕ, 0 < k ∧ i.val ∈ dom F k := by
    obtain ⟨⟨a,ha,hz⟩,w,⟨b,hb,hw⟩,hf⟩ := hu i.property
    refine ⟨a*b,mul_pos ha hb,mem_filter.mpr ⟨?_,w,?_,hf⟩⟩
    · rw [mem_roots (mul_pos ha hb),pow_mul,hz,one_pow]
    rw [mem_roots (mul_pos ha hb),mul_comm,pow_mul,hw,one_pow]
  choose k hk hmem using he
  let h := ∏ i : U, k i
  have hh : 0 < h := prod_pos (fun i _ => hk i)
  refine ⟨h,hh,?_⟩
  intro z hz
  let i : U := ⟨z,hz⟩
  obtain ⟨hx,w,hy,hf⟩ := mem_filter.mp (hmem i)
  have hsub : roots (k i) ⊆ roots h := by
    intro x ha
    obtain ⟨r,hr⟩ := dvd_prod_of_mem k (mem_univ i)
    rw [mem_roots hh,show h = k i * r from hr,pow_mul,(mem_roots (hk i)).mp ha,one_pow]
  exact mem_filter.mpr ⟨hsub hx,w,hsub hy,hf⟩

theorem dom_subset (F : Form) (hh : 0 < h) : (dom F h : Set ℂ) ⊆ torsion F := by
  intro z hz
  obtain ⟨hx,w,hw,he⟩ := mem_filter.mp hz
  exact ⟨⟨h,hh,(mem_roots hh).mp hx⟩,w,⟨h,hh,(mem_roots hh).mp hw⟩,he⟩

theorem torsion_finite (hf : F.Proper) (hm : F.Mixed) : (torsion F).Finite := by
  by_contra hn
  obtain ⟨U,hU,hc⟩ := Set.Infinite.exists_subset_card_eq hn 15
  obtain ⟨h,hh,hb⟩ := common_order hU
  have := (card_le_card hb).trans (fourteen (graph_sample hf hm) hh)
  omega

theorem realized (hf : F.Proper) (hm : F.Mixed) :
    ∃ h : ℕ, 0 < h ∧ torsion F = (dom F h : Set ℂ) := by
  let g := torsion_finite hf hm
  obtain ⟨h,hh,hU⟩ := common_order (F := F) (U := g.toFinset) (by simp)
  exact ⟨h,hh,Set.Subset.antisymm (by simpa using coe_subset.mpr hU) (dom_subset F hh)⟩

/-- The full torsion intersection theorem, with no common order in its statement. -/
theorem fu (hf : F.Proper) (hm : F.Mixed) :
    (torsion F).Finite ∧ (torsion F).ncard ≤ 14 := by
  refine ⟨torsion_finite hf hm,?_⟩
  obtain ⟨h,hh,he⟩ := realized hf hm
  rw [he,Set.ncard_coe_finset]
  exact fourteen (graph_sample hf hm) hh

/-- Coefficient form using the usual numerator-first convention. -/
theorem projective_fourteen {a b c d : ℂ} (hdet : a*d ≠ b*c)
    (hd : a ≠ 0 ∨ d ≠ 0) (ho : b ≠ 0 ∨ c ≠ 0) :
    let S := {z : ℂ | (∃ h : ℕ, 0 < h ∧ z^h = 1) ∧
      ∃ w : ℂ, (∃ k : ℕ, 0 < k ∧ w^k = 1) ∧ (c*z+d)*w = a*z+b}
    S.Finite ∧ S.ncard ≤ 14 := by
  apply fu (F := ⟨c,d,a,b⟩)
  · change c*b ≠ d*a
    rw [mul_comm c,mul_comm d]
    exact Ne.symm hdet
  exact ⟨ho.symm,hd.symm⟩

end Directions.BandGap.Lift.Fu
