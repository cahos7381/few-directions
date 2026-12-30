module

public import Addenda.Angles.AngleSieveConductor

/-!
# Reading the eventual divisibility condition from bounded grids
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
open AngleGrid AngleRay
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
variable {S B : Set ℕ} {h H T L : ℕ}

theorem support_pos (h : N∈support a f) : 0<N := by
  obtain ⟨_,hz⟩ := h;exact hz.1

theorem boundary_pos (h : N∈boundary a f) : 0<N := by
  obtain ⟨_,hz⟩ := h;exact hz.1

theorem boundary_shift (h : N∈boundary a f) : shift (support a f) N :=
  fun _ hu => support_add hu h

theorem support_closed (a : ι) (f : ι → ℝ) : closed (support a f) := by
  rintro N ⟨v,hv⟩
  exact boundary_shift ⟨_,hv.1,hv.2.1,relaxed hv.2.2⟩

variable [Fintype ι]

theorem descends_grid (a : ι) (f : ι → ℝ) :
    descends (support a f) (ceilingSize (Fintype.card ι)) (tinyCost (Fintype.card ι)) := by
  intro N hn hl
  obtain ⟨M,K,hk,hm,hw,hb⟩ := (support_iff hl).mp hn
  exact ⟨M,K,hk,hm,boundary_pos hw,hb,boundary_shift hw⟩

def boundedGrids (a : ι) (f : ι → ℝ) :=
  (range (secondCost (Fintype.card ι)+1)).filter fun N => N∈support a f

theorem mem_bounded : N∈boundedGrids a f ↔ N≤secondCost (Fintype.card ι) ∧ N∈support a f := by
  simp only [boundedGrids,mem_filter,mem_range,Nat.lt_succ_iff]

theorem initial (a : ι) (f : ι → ℝ) :
    ∃ M∈support a f, M≤ceilingSize (Fintype.card ι) := by
  obtain ⟨M,hM,hb,z,hz,hc⟩ := transfer_index a f
  exact ⟨M,⟨z,hM,hz,hc⟩,hb⟩

theorem common_initial (hh : ∀ u∈boundedGrids a f,h∣u) :
    ∀ N∈support a f,h∣N := by
  obtain ⟨v,hv,hl⟩ := initial a f
  have hc := hh v (mem_bounded.mpr ⟨hl.trans (Nat.le_add_right _ _),hv⟩)
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hn
    by_cases hu : N≤ceilingSize (Fintype.card ι)
    · exact hh N (mem_bounded.mpr ⟨hu.trans (Nat.le_add_right _ _),hn⟩)
    obtain ⟨M,K,he,hm,hk,hb,hw⟩ := descends_grid a f _ hn (not_le.mp hu)
    have hd := hh (v+K) (mem_bounded.mpr ⟨Nat.add_le_add hl hb,hw _ hv⟩)
    rw [he]
    exact dvd_add (ih _ (by omega) hm) ((Nat.dvd_add_iff_right hc).mpr hd)

end AngleSieve

end Directions
