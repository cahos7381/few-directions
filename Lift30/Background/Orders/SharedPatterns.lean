module

public import Lift30.Background.Orders.SharedMatch
public import Directions.Conic.DuoSharp

/-!
# Independent choices of missing vertices in two opposite odd polygons
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B I U : Finset ℂ} {p q x u v : ℂ} {n D h : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

variable {T S : Finset ℂ} {r : ℝ} {t k : ℕ}

theorem opposite_layers (hh : 0 < h) (ha : A ⊆ roots h) (hb : B ⊆ roots h)
    (h₁ : h+4 < 2*A.card) (h₂ : h+4 < 2*B.card) : Layers A (negs B) h 1 (-1) := by
  refine ⟨hh,norm_one,by simp,?_,?_,h₁,by rwa [negs_size]⟩
  · intro x hx
    rw [mem_layer hh one_ne_zero,one_pow]
    exact (mem_roots hh).mp (ha hx)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨y,hb hy,neg_one_mul _⟩

theorem varied (hh : 0 < h) (ho : Odd h) (hr : 0 < r) (hl : r < 1)
    (ha : A ⊆ roots h) (hb : B ⊆ roots h) (ht : T ⊆ roots h)
    (h₁ : h+4 < 2*A.card) (h₂ : h+4 < 2*B.card) :
    crossCodes (front A T r) (rear B T r) = crossCodes (front (A ∪ B) T r) (rear (A ∪ B) T r) := by
  have hu := union_subset ha hb
  have hf : A ⊆ front A T r := subset_union_left
  have hg : negs B ⊆ rear B T r := by
    intro x hx
    exact mem_insert_of_mem (image_mono (-·) (show B ⊆ front B T r from subset_union_left) hx)
  apply Subset.antisymm
  · apply part (union_subset_union subset_union_left (Subset.refl _))
    exact insert_subset_insert 0 (image_mono (-·) (union_subset_union subset_union_right (Subset.refl _)))
  have h₃ : A.card ≤ (A ∪ B).card := card_le_card subset_union_left
  rw [palette hh ho hr hl hu ht (Subset.refl _) (OneLayer.of_dense hh hu (by omega))]
  apply union_subset
  · rw [←(opposite_layers hh ha hb h₁ h₂).palette]
    exact part hf hg
  intro d hd
  obtain ⟨⟨x,y⟩,hw,rfl⟩ := mem_image.mp hd
  obtain ⟨hx,hy⟩ := mem_product.mp hw
  rcases mem_union.mp hx with hx|hx
  · exact new_sub ha ht hh hr hl B (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
  refine mem_cross.mpr ⟨r • y,mem_union_right _ (mem_image_of_mem _ hy),
    -x,hg (mem_image_of_mem _ hx),?_,?_⟩
  · intro he
    exact distance (roots_unit hh (hb hx)) (roots_unit hh (ht hy)) hr hl (by rw [he,add_neg_cancel])
  rw [sub_neg_eq_add,add_comm]
  rfl

theorem folded_union (A B T : Finset ℂ) (r : ℝ) :
    front A T r ∪ negs (rear B T r) = insert 0 (front (A ∪ B) T r) := by
  ext x
  rw [mem_union,mem_negs,rear,mem_insert,neg_eq_zero]
  change (_ ∨ _ ∨ -x ∈ negs (front B T r)) ↔ _
  rw [mem_negs,neg_neg]
  simp only [front,mem_union,mem_insert]
  tauto

theorem face (hr : 0 < r) (hl : r < 1) (ha : ∀ x ∈ A, ‖x‖ = 1)
    (ht : ∀ x ∈ T, ‖x‖ = 1) :
    (front A T r).filter C₀ = A := by
  ext x
  rw [mem_filter,front,mem_union]
  exact ⟨fun ⟨hx,he⟩ => hx.resolve_right (fun h => hl.ne ((moved_norm hr ht h).symm.trans he)),
    fun hx => ⟨.inl hx,ha _ hx⟩⟩

theorem back (hr : 0 < r) (hl : r < 1) (hb : ∀ x ∈ B, ‖x‖ = 1)
    (ht : ∀ x ∈ T, ‖x‖ = 1) : (rear B T r).filter C₀ = negs B := by
  ext x
  rw [mem_filter,rear,mem_insert]
  change (_ ∨ x ∈ negs (front B T r)) ∧ _ ↔ _
  rw [mem_negs,mem_negs]
  conv_rhs => rw [←face hr hl hb ht,mem_filter,norm_neg]
  exact ⟨fun ⟨h,e⟩ => ⟨h.resolve_left (unit_ne e),e⟩,fun ⟨h,e⟩ => ⟨.inr h,e⟩⟩

end Duo

end Directions
