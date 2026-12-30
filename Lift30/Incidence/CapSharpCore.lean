/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpGrow

/-!
# Small exceptional pairs in the interior of a punctured polygon
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.CapSharp

open LinearBound Trim
variable {A P C : Finset ℂ} {r : ℝ} {n h k m : ℕ}

theorem central (hs : SymmetricAtZero C) (hg : General C) (hc : 3 ≤ C.card) :
    0 ∈ interior (convexHull ℝ (C : Set ℂ)) := by
  obtain ⟨x,hx⟩ := hg.hull_interior hc
  have he : -(C : Set ℂ) ⊆ (C : Set ℂ) := by
    intro z hz
    simpa using hs _ (Set.mem_neg.mp hz)
  have hu : -(convexHull ℝ (C : Set ℂ)) ⊆ convexHull ℝ (C : Set ℂ) := by
    rw [← convexHull_neg]
    exact convexHull_mono he
  have hx' : -x ∈ interior (convexHull ℝ (C : Set ℂ)) := by
    have hv : (fun z : ℂ => -z) ⁻¹' interior (convexHull ℝ (C : Set ℂ)) ⊆
        convexHull ℝ (C : Set ℂ) := by
      intro z hz
      exact hu (Set.mem_neg.mpr (interior_subset hz))
    exact interior_maximal hv (isOpen_interior.preimage continuous_neg)
      (by change - -x ∈ interior (convexHull ℝ (C : Set ℂ)); rwa [neg_neg])
  have h := (convex_convexHull ℝ (C : Set ℂ)).interior.midpoint_mem hx hx'
  simpa [midpoint_eq_smul_add] using h

theorem disk (hu : Phase.UnitSet A) (hl : imbalance A+3 ≤ A.card) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ Metric.ball (0 : ℂ) r ⊆ convexHull ℝ (A : Set ℂ) := by
  let C := A ∩ negs A
  have hs : C ⊆ A := inter_subset_left
  have he : SymmetricAtZero C := by
    intro x hx
    simp only [C,mem_inter,mem_negs,neg_neg] at hx ⊢
    exact hx.symm
  have hc : 3 ≤ C.card := by
    have ht := card_union_add_card_inter A (negs A)
    rw [negs_size] at ht
    unfold imbalance both at hl
    unfold C
    omega
  have hz := central he (hu.general.mono hs) hc
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp isOpen_interior _ hz
  refine ⟨min r 1,lt_min hr zero_lt_one,min_le_right ..,?_⟩
  exact (Metric.ball_subset_ball (min_le_left ..)).trans
    (hb.trans (interior_subset.trans (convexHull_mono (coe_subset.mpr hs))))

theorem marked_of_disk (hs : A ⊆ P) (hn : P.card = n) (hm : (lines P).card = m)
    (ha : A.card+k = n) (hl : k+5 ≤ A.card) (hu : Phase.UnitSet A)
    (hr : r ≤ 1) (hb : Metric.ball (0 : ℂ) r ⊆ convexHull ℝ (A : Set ℂ))
    (hd : ∀ x ∈ P, x ∉ A → ‖x‖ < r) : Marked P A n k m := by
  have he (x) (hx : x ∈ P) : ‖x‖ ≤ 1 := by
    by_cases hh : x ∈ A
    · exact (hu _ hh).le
    exact (hd _ hx hh).le.trans hr
  have h₀ := card_sdiff_add_card_eq_card hs
  refine ⟨hs,hn,hm,ha,fun _ hx => extreme_of_unit (fun _ h => (hu _ h).le) hx (hu _ hx),?_,hu,?_⟩
  · have hh : innerPoints P = P \ A := by
      ext x
      rw [mem_sdiff]
      refine ⟨fun hx => ⟨(mem_inner.mp hx).1,fun hh =>
        inner_not_vertex hx (extreme_of_unit he (hs hh) (hu _ hh))⟩,?_⟩
      rintro ⟨hx,hx'⟩
      exact mem_inner.mpr ⟨hx,interior_maximal (hb.trans (convexHull_mono (coe_subset.mpr hs)))
        Metric.isOpen_ball (by rw [Metric.mem_ball,dist_zero_right];exact hd _ hx hx')⟩
    rw [hh]
    omega
  intro B hB hc hq
  have h₁ : B \ A ⊆ P \ A := sdiff_subset_sdiff hB (Subset.refl _)
  have h₂ := card_le_card h₁
  have h₃ := card_sdiff_add_card_inter B A
  have h₄ := circle_determines (by omega : 5 ≤ (B ∩ A).card) hu hq
  apply eq_of_subset_of_card_le _ hc
  intro x hx
  by_contra hh
  have := (hd x (hB hx) hh).trans_le hr
  rw [h₄ _ hx] at this
  exact lt_irrefl _ this

theorem cut (hh : 0 < h) (he : Even h) {a b l : ℕ}
    (hl : a + 2*l + b = h) (hd : h+2 < 2*a) (hb : b ≤ a) :
    ∃ A, OneLayer A h ∧ A.card = a ∧ imbalance A = b := by
  have hs : SymmetricAtZero (roots h) := fun _ hx => Moving.neg_root hh he hx
  have hn : 0 ∉ roots h := fun hz => unit_ne (roots_unit hh hz) rfl
  obtain ⟨I,hI,hi,hi'⟩ := free_selection hn
    (show 2*(l+b) ≤ (roots h).card by rw [card_roots hh];omega)
  obtain ⟨J,hJ,hj⟩ := exists_subset_card_eq (show l ≤ I.card by omega)
  obtain ⟨ha,hb⟩ := cut_sizes hs hI hi hJ (show I.card = J.card+b by omega)
  rw [card_roots hh] at ha
  exact ⟨_,OneLayer.of_dense hh sdiff_subset (by omega),by omega,hb⟩

end Directions.BandGap.Lift.CapSharp
