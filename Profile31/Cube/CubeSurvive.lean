/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Cube.CubeFibre

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Cube

/-! Most coordinate toggles survive on average. -/

open Real

variable {ι : Type} {A : Finset ℂ} {e : ℕ}

theorem edge_iff (C : Finset (ι → Bool)) (i : ι) (b : ι → Bool) :
    b∈edges C i ↔ b∈C ∧ toggle i b ∈ C := mem_filter

variable [Fintype ι] {v : ι → ℂ}

theorem survives (hs : ∀ i, Step A e (v i)) (b : ι → Bool) (i : ι) :
    A.card-e ≤ ((total A v).filter fun z => b∈edges (cloud A v z) i).card := by
  let t := word v b-word v (toggle i b)
  have ht : Step A e t := by
    rw [show t = _ from toggle_sum v b i]
    split
    · exact hs i
    exact (hs i).neg
  apply (survivors ht).trans
  apply card_le_card_of_injOn (fun x => x+word v b) _ (fun _ _ _ _ he => add_right_cancel he)
  intro x hx
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,mem_univ b,mem_image_of_mem _ hx⟩,?_⟩
  dsimp only
  rw [edge_iff,in_cloud,in_cloud,add_sub_cancel_right,add_sub_assoc]
  exact ⟨hx,hh⟩

theorem tally (hs : ∀ i, Step A e (v i)) (i : ι) :
    2^Fintype.card ι*(A.card-e) ≤ ∑ z∈total A v, (edges (cloud A v z) i).card := by
  have he z : edges (cloud A v z) i = univ.filter fun b => b∈edges (cloud A v z) i := by
    ext; simp
  calc
    _ = ∑ _b : ι → Bool, (A.card-e) := by simp
    _ ≤ ∑ b : ι → Bool, ((total A v).filter fun z => b∈edges (cloud A v z) i).card :=
      sum_le_sum fun b _ => survives hs b i
    _ = _ := by
      conv_rhs => enter [2,z];rw [he z]
      simp only [card_filter]
      rw [sum_comm]

theorem tally_all (hs : ∀ i, Step A e (v i)) :
    (Fintype.card ι:ℝ)*(2^Fintype.card ι*((A.card-e:ℕ):ℝ)) ≤
      ∑ z∈total A v, ∑ i, ((edges (cloud A v z) i).card:ℝ) := by
  have hh := sum_le_sum (s:=univ) fun i _ => tally hs i
  rw [sum_const,card_univ,smul_eq_mul,sum_comm] at hh
  exact_mod_cast hh

end Cube

end ComplexGap

end Directions.Critical
