module

public import Directions.Conic.PencilLabels

/-!
# Controlling label multiplicity by the two fixed directions
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Directions.ViewPencils
open Grid

variable {D : Finset ℝ} {L R : ℕ} {u v w e f g : ℝ}

variable {b : ℝ → ℕ}

/-- Each small block has at most L members. -/
def Thin (D : Finset ℝ) (b : ℝ → ℕ) (L : ℕ) :=
  ∀ i, (D.filter fun x => b x=i).card ≤ L

def labels (D : Finset ℝ) (b : ℝ → ℕ) : Finset Labels :=
  (D ×ˢ D ×ˢ D ×ˢ D).filter fun q =>
    Valid q ∧ b q.1=b q.2.2.1 ∧ b q.2.1=b q.2.2.1

def curves (D : Finset ℝ) (b : ℝ → ℕ) := (labels D b).image graph

theorem mem_labels : (u,v,w,e)∈labels D b ↔
    (u∈D ∧ v∈D ∧ w∈D ∧ e∈D) ∧ Valid (u,v,w,e) ∧ b u=b w ∧ b v=b w := by
  simp only [labels,mem_filter,mem_product]

theorem bound_by_fixed {I : Finset Labels} {X : Finset ℝ}
    (hb : Thin D b L) (hs : I ⊆ labels D b)
    (hf : ∀ q ∈ I, q.2.2.1 ∈ X ∧ q.2.2.2 ∈ X) : I.card ≤ L^2 * X.card^2 := by
  rw [sq X.card,←card_product]
  apply card_le_mul_card_image_of_maps_to (f:=fun q => q.2.2) (fun i hi =>
    mem_product.mpr (hf i hi))
  rintro ⟨w,e⟩ _
  let W := D.filter fun x => b x=b w
  have hm : W.card ≤ L := hb _
  have he : (W ×ˢ W).card ≤ L^2 := by
    rw [card_product,sq]
    exact Nat.mul_le_mul hm hm
  refine le_trans ?_ he
  apply card_le_card_of_injOn (fun q => (q.1,q.2.1))
  · rintro ⟨u,v,w',e'⟩ h
    obtain ⟨hi,hwe⟩ := mem_filter.mp h
    obtain ⟨⟨hu,hv,-⟩,-,hu',hv'⟩ := mem_labels.mp (hs hi)
    change (w',e')=(w,e) at hwe
    cases hwe
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hu,hu'⟩,mem_filter.mpr ⟨hv,hv'⟩⟩
  · rintro ⟨u,v,w',e'⟩ h ⟨u',v',w'',e''⟩ h' he
    have hwe : (w',e')=(w'',e'') := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
    change (u,v)=(u',v') at he
    cases he
    cases hwe
    rfl

theorem curves_card (hb : Thin D b L) : (curves D b).card ≤ L^2 * D.card^2 := by
  refine card_image_le.trans (bound_by_fixed hb (fun _ h => h) ?_)
  rintro ⟨u,v,w,e⟩ hi
  exact (mem_labels.mp hi).1.2.2

theorem good_curves {C : Curve} (hc : C ∈ curves D b) : C.Good := by
  obtain ⟨⟨u,v,w,e⟩,h,rfl⟩ := mem_image.mp hc
  exact valid_graph (mem_labels.mp h).2.1

theorem labels_fiber (hb : Thin D b L) (C : Curve) :
    ((labels D b).filter fun q => graph q=C).card ≤ L^2*2^2 := by
  let X := D.filter fun x => C.Hit (x,x)
  refine le_trans (b:=L^2*X.card^2) (bound_by_fixed hb (filter_subset ..) ?_)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Curve.fixed_bound D C) _))
  rintro ⟨u,v,w,e⟩ h
  obtain ⟨hi,rfl⟩ := mem_filter.mp h
  have ⟨hw,he⟩ := (mem_labels.mp hi).1.2.2
  exact ⟨mem_filter.mpr ⟨hw,hit_w⟩,mem_filter.mpr ⟨he,hit_e⟩⟩

theorem fiber_total (hb : Thin D b L) (f : Curve → ℕ) :
    ∑ q ∈ labels D b, f (graph q) ≤ (L^2*2^2)*∑ C ∈ curves D b, f C := by
  have hm : ∀ q ∈ labels D b, graph q ∈ curves D b := fun _ h => mem_image_of_mem _ h
  rw [←sum_fiberwise_of_maps_to hm (fun q => f (graph q)),mul_sum]
  apply sum_le_sum
  intro C _
  calc
    _ = ∑ _q ∈ labels D b with graph _q=C, f C := by
      refine sum_congr rfl ?_
      exact fun i hi => congrArg f (mem_filter.mp hi).2
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (labels_fiber hb C)

end Directions.ViewPencils
