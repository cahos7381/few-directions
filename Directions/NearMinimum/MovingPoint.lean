module

public import Directions.Occupancy.Shapes
public import Directions.NearMinimum.CircleRange
public import Mathlib.Analysis.Real.Cardinality

/-!
# A moving point gives continuum many affine classes

With a fixed spanning set A in the plane, any one affine class can
contain only finitely many different extensions of A by a single point.
This avoids any assumption about which point an affine map preserves.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Moving

open Cardinal

variable {A : Finset ℂ} {n m : ℕ} {s : Set ℝ} {f : ℝ → ℂ}

theorem upper (n m : ℕ) : Cardinal.mk (shapes n m) ≤ 𝔠 := by
  have hs : shapes n m ⊆ Set.range affineClass := by
    rintro _ ⟨P,_,_,_,_,_,rfl⟩
    exact ⟨P,rfl⟩
  exact (mk_le_mk_of_subset hs).trans (mk_range_le.trans
    (by rw [mk_finset_of_infinite,mk_complex]))

theorem finite_parameter {ι : Type} (hA : affineSpan ℝ (A : Set ℂ) = ⊤)
    (P : Finset ℂ) (g : ι → ℂ) (hi : Function.Injective g)
    (hn : ∀ x, g x ∉ A) (he : ∀ x, affineClass (insert (g x) A) = affineClass P) :
    Finite ι := by
  classical
  choose F hF using fun x => affineClass_eq_iff.mp (he x)
  let restrict (x : ι) (a : A) : P :=
    ⟨F x a,by rw [← hF x];exact mem_image_of_mem _ (mem_insert_of_mem a.property)⟩
  refine Finite.of_injective restrict ?_
  intro x y hxy
  have h : F x = F y := by
    apply AffineEquiv.toAffineMap_injective
    apply AffineMap.ext_on hA
    intro a ha
    exact congrArg Subtype.val (congrFun hxy ⟨a,ha⟩)
  have hv := hF x
  rw [h,← hF y] at hv
  have hm : F y (g x) ∈ (insert (g y) A : Finset ℂ).image (F y) := by
    rw [← hv]
    exact mem_image_of_mem _ (mem_insert_self ..)
  obtain ⟨z,hz,hz'⟩ := mem_image.mp hm
  have hz'' := (F y).injective hz'
  subst z
  exact hi ((mem_insert.mp hz).resolve_right (hn _))

theorem continuum_of_family (hA : affineSpan ℝ (A : Set ℂ) = ⊤) (hs : Cardinal.mk s = 𝔠)
    (hi : Set.InjOn f s) (hn : ∀ x ∈ s, f x ∉ A)
    (he : ∀ x ∈ s, affineClass (insert (f x) A) ∈ shapes n m) :
    Cardinal.mk (shapes n m) = 𝔠 := by
  let g : s → shapes n m := fun x => ⟨_,he x x.property⟩
  have hf (C : shapes n m) : Cardinal.mk (g ⁻¹' {C}) ≤ ℵ₀ := by
    obtain ⟨P,_,_,_,_,_,hP⟩ := C.property
    have ht : Finite ↥(g ⁻¹' {C}) := by
      apply finite_parameter hA P (fun x => f (x.val : ℝ))
      · exact fun x y h => Subtype.ext (Subtype.ext (hi x.val.property y.val.property h))
      · exact fun x => hn _ x.val.property
      intro x
      have h : g x.val = C := x.property
      exact (congrArg Subtype.val h).trans hP.symm
    exact (mk_lt_aleph0 _).le
  apply le_antisymm (upper n m)
  by_contra! h
  have hv := mk_le_mk_mul_of_mk_preimage_le g hf
  rw [hs] at hv
  exact (mul_lt_of_lt aleph0_lt_continuum.le h aleph0_lt_continuum).not_ge hv

open Filter Topology

theorem open_fresh (A : Finset ℂ) : IsOpen {p | Fresh A p} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hp' : Fresh A p := hp
  have hn : ∀ᶠ q in 𝓝 p, q ∉ A :=
    (finite_toSet A).isClosed.isOpen_compl.mem_nhds hp'.1
  have he : ∀ᶠ q in 𝓝 p, ∀ x ∈ A, fan q x ∉ codes A := by
    rw [eventually_all_finset]
    intro x hx
    have hv : x ≠ p := fun h => hp'.1 (h ▸ hx)
    have ht : ContinuousAt (fun q => fan q x) p := by
      unfold fan code
      exact (continuousAt_const.sub continuousAt_id).div
        (by fun_prop) (by simp [sub_eq_zero]; exact (starRingEnd ℂ).injective.ne hv)
    exact ht.preimage_mem_nhds
      ((finite_toSet (codes A)).isClosed.isOpen_compl.mem_nhds (hp'.2 x hx))
  exact hn.and he

theorem inside_class (hu : Phase.UnitSet A) {p : ℂ}
    (hp : p ∈ interior (convexHull ℝ (A : Set ℂ))) (hf : Fresh A p) :
    affineClass (insert p A) ∈ shapes (A.card+1) ((lines A).card + A.card) := by
  have hg := Filling.general_fan hu hf.inj
  have hh : convexHull ℝ (↑(insert p A : Finset ℂ) : Set ℂ) =
      convexHull ℝ (A : Set ℂ) := by
    rw [coe_insert]
    exact Set.Subset.antisymm
      (convexHull_min (Set.insert_subset (interior_subset hp) (subset_convexHull ..))
        (convex_convexHull ..)) (convexHull_mono (Set.subset_insert ..))
  refine ⟨_,p,card_insert_of_notMem hf.1,hg,(single_iff_unique hg).mpr ?_,hf.count,rfl⟩
  rw [UniqueInterior,hh]
  refine ⟨mem_insert_self ..,hp,?_⟩
  intro x hx hxi
  apply (mem_insert.mp hx).resolve_right
  intro h
  exact Set.disjoint_left.mp (disjoint_interior_extremePoints _) hxi
    (extreme_of_unit (fun t ht => (hu t ht).le) h (hu x h))

theorem inside_many (hu : Phase.UnitSet A) (hc : 3 ≤ A.card) :
    Cardinal.mk (shapes (A.card+1) ((lines A).card + A.card)) = 𝔠 := by
  have hi := hu.general.hull_interior hc
  obtain ⟨p,hp,hf⟩ := fresh_open A isOpen_interior hi
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp
    (isOpen_interior.inter (open_fresh A)) p (Set.mem_inter hp hf)
  let f : ℝ → ℂ := fun x => p + x
  have ht (x) (hx : x ∈ Set.Ioo 0 r) : f x ∈ Metric.ball p r := by
    rw [Metric.mem_ball,dist_eq_norm]
    unfold f
    rw [add_sub_cancel_left,Complex.norm_of_nonneg hx.1.le]
    exact hx.2
  refine continuum_of_family (A := A) (f := f)
    (interior_convexHull_nonempty_iff_affineSpan_eq_top.mp hi) (mk_Ioo_real hr) ?_ ?_ ?_
  · exact fun _ _ _ _ he => ofReal_injective (add_left_cancel he)
  · exact fun x hx => (show Fresh A (f x) from (hs (ht _ hx)).2).1
  exact fun x hx => inside_class hu (hs (ht _ hx)).1 (hs (ht _ hx)).2

theorem many_high (hn : 4 ≤ n) (hl : 2*n ≤ m+2) (hu : m ≤ n.choose 2) :
    Cardinal.mk (shapes n m) = 𝔠 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [Nat.choose_succ_succ,Nat.choose_one_right] at hu
  change m ≤ a + a.choose 2 at hu
  obtain ⟨A,hA,hU,hk⟩ := circle_range (a := a) (k := m-a) (by omega) (by omega) (by omega)
  have ht := inside_many hU (by omega)
  rwa [hA,hk,Nat.sub_add_cancel (by omega)] at ht

end Moving

end Directions
