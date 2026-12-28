module

public import Directions.Conic.PencilFiber

/-!
# An elementary fourteenth-power upper bound for the number of extendible slope triples
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Directions.ViewPencils
open Grid

variable {D : Finset ℝ} {L R : ℕ} {u v w e f g : ℝ}

variable {b : ℝ → ℕ}

def samples (D : Finset ℝ) (C : Curve) := (D ×ˢ D).filter C.Hit

def keys (D : Finset ℝ) (b : ℝ → ℕ) : Finset (ℝ × ℝ × ℝ) :=
  (labels D b).biUnion fun q =>
    (samples D (graph q)).image fun p => (q.1,q.2.2.2,p.1)

theorem incidence_total (hr : 0 < R) (hd : D.card ≤ R^5) (hb : Thin D b L) :
    ∑ C ∈ curves D b, (samples D C).card ≤ 16*(4*L^2+4096)*R^14 := by
  have ho : ∀ C ∈ curves D b, Orderable (Curve.Hit C) :=
    fun _ hc => Curve.ordered (good_curves hc)
  have hp : DeterminedByThree Curve.Hit (curves D b) :=
    fun _ hc _ _ _ _ _ => Curve.unique (good_curves hc)
  have hs : ∀ C ∈ curves D b, samples D C ⊆ D ×ˢ D := fun _ _ => filter_subset ..
  have ht : ∀ C ∈ curves D b, ∀ p ∈ samples D C, C.Hit p :=
    fun _ _ _ hp => (mem_filter.mp hp).2
  have hcard := (curves_card hb).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2))
  refine (grid_total hr hd ho hp hs ht).trans ?_
  calc
    _ ≤ 16*(L^2*(R^5)^2*(4*R^4)+4096*R^14) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcard) _)
    _ = _ := by ring

/-- No curve-incidence assumption is needed. For D of size at most R⁵
    there are O(L⁴R¹⁴) possible labels, where L bounds a small block. -/
theorem keys_card (hr : 0 < R) (hd : D.card ≤ R^5) (hb : Thin D b L) :
    (keys D b).card ≤ 64*L^2*(4*L^2+4096)*R^14 := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ q ∈ labels D b, (samples D (graph q)).card := by
      exact sum_le_sum (fun _ _ => card_image_le)
    _ ≤ L^2*2^2*∑ C ∈ curves D b, (samples D C).card :=
      fiber_total hb (fun C => (samples D C).card)
    _ ≤ L^2*2^2*(16*(4*L^2+4096)*R^14) :=
      Nat.mul_le_mul_left _ (incidence_total hr hd hb)
    _ = _ := by ring

theorem mem_keys (hu : u∈D) (hv : v∈D) (hw : w∈D) (he : e∈D) (hf : f∈D) (hg : g∈D)
    (h : Valid (u,v,w,e)) (h₁ : b u=b w) (h₂ : b v=b w)
    (hh : (graph (u,v,w,e)).Hit (f,g)) : (u,e,f) ∈ keys D b := by
  refine mem_biUnion.mpr ⟨(u,v,w,e),mem_labels.mpr ⟨⟨hu,hv,hw,he⟩,h,h₁,h₂⟩,?_⟩
  exact mem_image.mpr ⟨(f,g),mem_filter.mpr ⟨mem_product.mpr ⟨hf,hg⟩,hh⟩,rfl⟩

end Directions.ViewPencils
