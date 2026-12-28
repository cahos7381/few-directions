module

public import Directions.Margin.Sift27CrossCount

/-!
# Finite lists of nearest neighbors with bounded multiplicity including all ties
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a b c d u v w x y z : ℂ} {k t : ℝ}
variable {s : ℂ → ℂ} {x' y' z' : ℂ}
open Dilations
variable {E F : Finset (ℂ × ℂ)} {K D₀ : ℕ} {Q : Finset Five}
variable {f g h : ℂ → ℂ} {i j l : ℂ}
open Wiring.Sectors

variable {m : ℕ}

def nearest (P : Finset ℂ) (m : ℕ) (x : ℂ) :=
  P.filter fun y => (P.filter fun z => ‖z-x‖ ≤ ‖y-x‖).card ≤ m

theorem nearest_size (P : Finset ℂ) (m : ℕ) (x : ℂ) :
    (nearest P m x).card ≤ m := by
  rcases (nearest P m x).eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨y,hy,hle⟩ := (nearest P m x).exists_max_image (fun y => ‖y-x‖) he
  have hs : nearest P m x ⊆ P.filter fun z => ‖z-x‖ ≤ ‖y-x‖ :=
    fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,hle z hz⟩
  exact (card_le_card hs).trans (mem_filter.mp hy).2

def localPoint (P : Finset ℂ) (m i : ℕ) (x : ℂ) : ℂ :=
  if hi : i < (nearest P m x).card
  then ((nearest P m x).equivFin.symm ⟨i,hi⟩).val else x

theorem local_index (hy : y ∈ nearest P m x) :
    ∃ i ∈ range m, localPoint P m i x = y := by
  let i := (nearest P m x).equivFin ⟨y,hy⟩
  refine ⟨i.val,mem_range.mpr (i.isLt.trans_le (nearest_size P m x)),?_⟩
  rw [localPoint,dite_eq_left i.isLt]
  exact congrArg Subtype.val ((nearest P m x).equivFin.symm_apply_apply ⟨y,hy⟩)

theorem local_of_disk {r : ℝ} (hy : y ∈ P) (hd : ‖y-x‖ ≤ r)
    (hc : (P.filter fun z => ‖z-x‖ ≤ r).card ≤ m) :
    ∃ i ∈ range m, localPoint P m i x = y := by
  apply local_index
  refine mem_filter.mpr ⟨hy,(card_le_card ?_).trans hc⟩
  intro z hz
  exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans hd⟩

end Directions.BandGap.Sift
