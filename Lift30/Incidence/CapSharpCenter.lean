/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapLine
public import Directions.NearMinimum.LinearModel

/-!
# Adding the origin to an antipodally symmetric set

It suffices that the retained points span all the directions of the
symmetric set. This also covers a polygon with one vertex removed.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open LinearBound
variable {P Q A : Finset ℂ} {B h k t n : ℕ} {x : ℂ}

theorem LineBound.insert_point (hp : LineBound P B) (x : ℂ) : LineBound (insert x P) (B+1) := by
  intro Y hs hy
  have hu : Y.erase x ⊆ P := by
    intro y hh
    obtain ⟨hn,hm⟩ := mem_erase.mp hh
    exact (mem_insert.mp (hs hm)).resolve_left hn
  have hc := hp _ hu (hy.subset (coe_subset.mpr (erase_subset ..)))
  rw [card_erase_eq_ite] at hc
  split at hc <;> omega

namespace CapSharp

theorem center_codes (hs : SymmetricAtZero P) (hz : 0 ∉ P) :
    codes (insert 0 P) = codes P := by
  rw [codes_insert hz,union_eq_left]
  apply image_subset_iff.mpr
  intro x hx
  have hn : x ≠ 0 := fun he => hz (he ▸ hx)
  have he : x ≠ -x := fun h => hn (neg_eq_self.mp h.symm)
  rw [fan,sub_zero,← Chord.pole_code hn]
  exact code_sub_mem (hs _ hx) hx he.symm

theorem center_lines (hs : SymmetricAtZero P) (hz : 0 ∉ P) (hq : Q ⊆ P)
    (he : codes Q = codes P) : (lines (insert 0 Q)).card = (lines P).card := by
  have hc : codes (insert 0 Q) = codes P := by
    apply Subset.antisymm
    · exact (codes_mono (insert_subset_insert 0 hq)).trans (center_codes hs hz).le
    rw [← he]
    exact codes_mono (subset_insert ..)
  rw [card_lines,hc,← card_lines]

theorem circle (hu : ∀ z ∈ A, ‖z‖ = 1) : OnConic A := by
  refine ⟨1,0,1,0,0,-1,Or.inl one_ne_zero,?_⟩
  intro z hz
  have hn := normSq_eq_norm_sq z
  rw [normSq_apply,hu z hz] at hn
  linarith

theorem adjoin (hp : Built P h k) (hq : Q ⊆ P) (hc : codes Q = codes P)
    (ha : A ⊆ Q) (hn : Q.card+1 = n) (hv : A.card+(2*k+1) = n)
    (hl : 2*k+1+5 ≤ A.card) (ht : 3 ≤ t) (hr : roots t ⊆ A)
    (hu : ∀ z ∈ A, ‖z‖ = 1) (hd : ∀ z ∈ Q, z ∉ A → ‖z‖ < 1/2) :
    LineBound (insert 0 Q) 3 ∧ Marked (insert 0 Q) A n (2*k+1) ((k+1)*h+k^2) := by
  have hz : 0 ∉ Q := fun h => hp.nz (hq h)
  refine ⟨(LineBound.of_general (hp.gen.mono hq)).insert_point 0,
    marked_of_polygon (ha.trans (subset_insert ..)) (by rwa [card_insert_of_notMem hz])
      ((center_lines hp.symm hp.nz hq hc).trans hp.dirs) hv hl ht hr hu ?_⟩
  intro z hz' h
  rcases mem_insert.mp hz' with rfl|hz'
  · norm_num
  exact hd z hz' h

end CapSharp
end Directions.BandGap.Lift
