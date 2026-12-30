module

public import Addenda.Limits.ScaleDistance

/-!
# Uniform boundedness of the complex ratios of parallel edges
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Scale

open scoped Classical
open Gauge Parcel Atlas
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l o r₁ r₂ : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

open Filter
open scoped Topology
variable {α : Type} {F : Filter α} {w : α → ι → ℂ} {g : α → ι → ℂ}

variable [Fintype ι]

theorem uniform (ι : Type) [Fintype ι] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j : ι, i≠j →
      ∀ x y : ι → ℂ, admissible x y → ε ≤ gap x y i j := by
  have ht : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j : ι, i≠j →
      ∀ x y : ι → ℂ, admissible x y → ε ≤ gap x y i j := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hn : i=j
    · exact Eventually.of_forall fun _ h => False.elim (h hn)
    obtain ⟨r,hr,h⟩ := fixed_pair hn
    have hl : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < r :=
      (gt_mem_nhds hr : ∀ᶠ ε in 𝓝 (0:ℝ), ε < r).filter_mono nhdsWithin_le_nhds
    exact hl.mono fun _ he _ x y ha => he.le.trans (h x y ha)
  exact (eventually_mem_nhdsWithin.and ht).exists

def sample (x y : ι → ℂ) := Proper univ x y ∧ spans univ x y ∧ short x y

theorem sample.compact (h : sample x y) :
    ∃ u v, data x y u v ∧ admissible u v := by
  obtain ⟨u,v,ht,hb⟩ := exists_box h.2.1
  obtain ⟨hp,_,hs⟩ := h
  have he := ht.budget hp
  exact ⟨u,v,ht,hb,ht.proper hp,by unfold short at *;omega⟩

theorem bounded_ratios (ι : Type) [Fintype ι] :
    ∃ B : ℝ, 0 < B ∧ ∀ x y : ι → ℂ, sample x y → ∀ i j k l, k≠l →
      ∀ t : ℂ, ratio x y i j k l t → ‖t‖ ≤ B := by
  obtain ⟨ε,hε,hs⟩ := uniform ι
  refine ⟨4/ε,by positivity,?_⟩
  intro x y hp i j k l hn t ht
  obtain ⟨u,v,hd,ha⟩ := hp.compact
  rw [le_div_iff₀ hε]
  calc
    _ ≤ ‖t‖ * gap u v k l :=
      mul_le_mul_of_nonneg_left (hs k l hn u v ha) (norm_nonneg _)
    _ = gap u v i j := (hd.ratio ht).gap_eq.symm
    _ ≤ _ := ha.1.gap_le i j

def ratios (i j k l : ι) : Set ℂ :=
  {t | ∃ x y : ι → ℂ, sample x y ∧ ratio x y i j k l t}

theorem ratios_bounded (i j : ι) (hn : k≠l) :
    ∃ B : ℝ, ∀ t∈ratios i j k l, ‖t‖ ≤ B := by
  obtain ⟨B,_,h⟩ := bounded_ratios ι
  exact ⟨B,fun t ⟨x,y,hp,ht⟩ => h x y hp i j k l hn t ht⟩

end Scale

end Directions
