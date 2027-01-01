/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemExample29
public import Odd31.Segments.SystemLatticeCount
public import Odd31.Segments.SystemGeometry

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A 29-point set with 30 directions and maximum system size 25. -/

namespace System

namespace Lattice.Example29

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def representatives : List ℕ :=
  [2728,1920,1719,1619,1121,828,1727,1219,1119,1928,921,923,925,927,1720,
   1620,1822,1320,1120,1020,1021,827,728,1827,1828,1728,1528,1026,1228,1128]

theorem size : exampleSet.card = 29 := point_count (L:=pts) (by decide +kernel)

theorem directions : (lines exampleSet).card = 30 :=
  lines_count (L:=pts) (R:=representatives) (by decide +kernel)

theorem noncollinear : ¬ Collinear ℝ (exampleSet : Set ℂ) := by
  have ha : xy (-3,-8) ∈ exampleSet :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.getElem_mem (l:=pts) (n:=0) (by decide),rfl⟩)
  have hb : xy (-3,-6) ∈ exampleSet :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.getElem_mem (l:=pts) (n:=1) (by decide),rfl⟩)
  have hc : xy (-1,0) ∈ exampleSet :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.getElem_mem (l:=pts) (n:=9) (by decide),rfl⟩)
  intro h
  obtain ⟨p,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  obtain ⟨a,haa⟩ := hv _ ha
  obtain ⟨b,hbb⟩ := hv _ hb
  obtain ⟨c,hcc⟩ := hv _ hc
  have he : turn (xy (-3,-8)) (xy (-3,-6)) (xy (-1,0)) = 0 := by
    rw [haa,hbb,hcc]
    simp only [turn,det,vadd_eq_add,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  norm_num [turn,det,xy] at he

/-- A universal bound of $N-3$ fails outside the critical setting. -/
theorem counterexample : ¬ HasSize exampleSet (exampleSet.card - 3) := by
  intro h
  have := example_upper h
  rw [size] at this
  omega

theorem example_exact : exampleSet.card = 29 ∧ ¬Collinear ℝ (exampleSet : Set ℂ) ∧
    (lines exampleSet).card = 30 ∧ Optimal exampleSet 25 :=
  ⟨size,noncollinear,directions,example_optimal⟩

end Lattice.Example29

theorem no_n_minus_three : ¬ ∀ P : Finset ℂ, ¬ Collinear ℝ (P : Set ℂ) → HasSize P (P.card-3) :=
  fun h => Lattice.Example29.counterexample (h _ Lattice.Example29.noncollinear)

end System


end Directions.Critical
