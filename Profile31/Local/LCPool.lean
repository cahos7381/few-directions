/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCPotential

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! The union of the translated small neighbourhoods is controlled
from every participating centre. Multiplicity is bounded by P. -/

namespace Frame

variable {q : ℂ} {n D P : ℕ} {B : Finset ℂ} (F : Frame q n D P B)

def pulled (x : ℂ) := F.small (q^n*x)

def pool (A : Finset ℂ) (x : ℂ) := B.biUnion (fun b => hood A F.pulled (x+b))

def fraction (A : Finset ℂ) (x : ℂ) := volume A F.pulled x / volume A F.large x

theorem pull_zero : F.pulled 0 := by simpa [pulled] using F.zero

theorem pull_large (hb : B.Nonempty) {y : ℂ} (hy : F.pulled y) : F.large y := by
  obtain ⟨b,hb⟩ := hb
  simpa using F.control b hb b hb y hy

theorem fraction_nonneg (A : Finset ℂ) (x : ℂ) : 0 ≤ F.fraction A x :=
  div_nonneg (vol_nonneg ..) (vol_nonneg ..)

theorem fraction_le (hb : B.Nonempty) (A : Finset ℂ) (x : ℂ) : F.fraction A x ≤ 1 := by
  by_cases h : volume A F.large x=0
  · simp [fraction,h]
  rw [fraction,div_le_one (lt_of_le_of_ne (vol_nonneg ..) (Ne.symm h))]
  apply Nat.cast_le.mpr
  exact card_le_card fun _ hh => member.mpr ⟨(member.mp hh).1,F.pull_large hb (member.mp hh).2⟩

theorem pool_bound (A : Finset ℂ) (x : ℂ) {b : ℂ} (hb : b∈B) :
    (F.pool A x).card ≤ (hood A F.large (x+b)).card := by
  apply card_le_card
  intro y hy
  obtain ⟨c,hc,hy⟩ := mem_biUnion.mp hy
  obtain ⟨hy,hu⟩ := member.mp hy
  exact member.mpr ⟨hy,by
    convert F.control c hc b hb _ hu using 1
    ring⟩

theorem overlap_bound (A : Finset ℂ) (x y : ℂ) :
    (B.filter fun b => y ∈ hood A F.pulled (x+b)).card ≤ D*P := by
  obtain ⟨f,hf⟩ := F.cover
  let S := B.filter fun b => y ∈ hood A F.pulled (x+b)
  let g := fun b : ℂ => q^n*(y-(x+b))
  have hg (b : ℂ) (hb : b∈S) : F.large (g b) :=
    F.enlarge _ (member.mp (mem_filter.mp hb).2).2
  have hh : Set.MapsTo (f ∘ g) (S : Set ℂ) (↑(univ : Finset (Fin D))) :=
    fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise hh]
  calc
    _ ≤ ∑ _i : Fin D, P := by
      refine sum_le_sum fun i _ => F.sparse _ (fun b hb =>
        (mem_filter.mp (mem_filter.mp hb).1).1) ?_
      intro b hb c hc
      obtain ⟨hb,hb'⟩ := mem_filter.mp hb
      obtain ⟨hc,hc'⟩ := mem_filter.mp hc
      have he := hf _ (hg c hc) _ (hg b hb) (hc'.trans hb'.symm)
      convert he using 1
      unfold g
      ring
    _ = _ := by simp

end Frame

end LocalSize

end ComplexGap

end Directions.Critical
