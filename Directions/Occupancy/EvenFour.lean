module

public import Directions.Occupancy.Winding
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Realizing 2n−4 for every even n at least six

The first three powers put the origin in the interior as soon as the
real part of the generator is negative.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {P B : Finset ℂ} {g : ℂ} {a n : ℕ}

theorem General.hull_interior (hg : General P) (hh : 3 ≤ P.card) :
    (interior (convexHull ℝ (P : Set ℂ))).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ ℂ ℂ]
  by_contra h
  have hl := Submodule.finrank_lt h
  rw [Complex.finrank_real_complex] at hl
  have hc : Collinear ℝ (P : Set ℂ) := collinear_iff_finrank_le_one.mpr (by omega)
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hh
  apply hg _ hx _ hy _ hz hxy hxz hyz
  exact hc.subset (by
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl <;> assumption)

theorem unit_single (hu : Phase.UnitSet B) (hg : General (insert 0 B))
    (hi : 0 ∈ interior (convexHull ℝ (↑(insert 0 B : Finset ℂ) : Set ℂ))) :
    SingleInterior (insert 0 B) 0 := by
  refine (single_iff_unique hg).mpr ⟨mem_insert_self ..,hi,?_⟩
  intro x hx h
  by_contra hn
  apply Set.disjoint_left.mp (disjoint_interior_extremePoints _) h
  exact extreme_of_unit (fun t ht => (mem_insert.mp ht).elim (by rintro rfl; simp)
      (fun h' => (hu _ h').le)) hx (hu _ ((mem_insert.mp hx).resolve_left hn))

theorem winding_nonvertex (hu : ‖g‖ = 1) (hr : g.re < 0) (hg : g ∈ P)
    (h1 : 1 ∈ P) (h2 : g^2 ∈ P) : ¬Vertex P 0 := by
  let C := convexHull ℝ (P : Set ℂ)
  have hm : g.re • g ∈ C := by
    have he : g.re • g = (1/2 : ℝ) • g^2 + (1/2 : ℝ) • (1 : ℂ) := by
      have hx : g^2+1 = ((2*g.re : ℝ) : ℂ)*g := by
        rw [← add_conj,add_mul,← pow_two,mul_comm (conj g),unit_conj hu]
      rw [← smul_add,hx,real_smul,real_smul]
      push_cast
      ring
    rw [he]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ h2) (subset_convexHull ℝ _ h1)
      (by norm_num) (by norm_num) (by norm_num)
  have h : 0 < 1 - g.re := by linarith
  intro hv
  apply unit_ne hu
  apply hv.2 (subset_convexHull ℝ _ hg) hm
  refine ⟨-g.re/(1-g.re),1/(1-g.re),div_pos (neg_pos.mpr hr) h,by positivity,?_,?_⟩
  · rw [← add_div,div_eq_iff h.ne']
    ring
  rw [smul_smul,← add_smul,div_mul_eq_mul_div,← add_div,one_mul,neg_add_cancel,zero_div,zero_smul]

theorem Phase.winding_model (hg : IsPrimitiveRoot g (2*a)) (ha : 3 ≤ a)
    (ho : Odd a) (hr : g.re < 0) :
    (insert 0 (arc g a)).card = a+1 ∧ General (insert 0 (arc g a)) ∧
      SingleInterior (insert 0 (arc g a)) 0 ∧ (lines (insert 0 (arc g a))).card + 2 = 2*a := by
  have hu := arc_unit hg (by omega)
  have hG := general_insert_zero hu (arc_free hg (by omega))
  have hc : (insert 0 (arc g a)).card = a+1 := by
    rw [card_insert_of_notMem (fun h => unit_ne (hu _ h) rfl),card_arc hg (by omega)]
  have hgp : g ∈ arc g a := mem_arc.mpr ⟨1,by omega,pow_one g⟩
  have hn := winding_nonvertex (P := insert 0 (arc g a)) (hu _ hgp) hr
    (mem_insert_of_mem hgp) (mem_insert_of_mem (mem_arc.mpr ⟨0,by omega,pow_zero g⟩))
    (mem_insert_of_mem (mem_arc.mpr ⟨2,by omega,rfl⟩))
  refine ⟨hc,hG,unit_single hu hG ?_,winding_count hg ha ho⟩
  by_contra h
  exact hn (hG.vertex_of_not_interior (mem_insert_self ..) h (hG.hull_interior (by omega)))

theorem even_four (hn : 6 ≤ n) (he : Even n) : 2*n-4 ∈ spectrum n := by
  have ho : Odd (n-1) := by rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega
  obtain ⟨g,hg,hr⟩ := Phase.winding_generator (by omega) ho
  obtain ⟨hc,hG,hi,hl⟩ := Phase.winding_model hg (by omega) ho hr
  exact ⟨_,_,hc.trans (by omega),hG,hi,by omega⟩

end Directions
