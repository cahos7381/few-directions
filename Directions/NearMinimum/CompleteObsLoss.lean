module

public import Directions.NearMinimum.CompleteObsColumn

/-!
# Transferring one-direction intersection bounds to full observer columns
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound Third
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
namespace Stage
variable (a₀ : Stage P X I T D Q)
include a₀

theorem first_cost {R : Finset Color} (hn : 6 ≤ P.card)
    (hp : p ∈ P \ X) (hr : R ⊆ column (contained I T X) T p) :
    R.card ≤ (R.image Prod.fst).card*(6*D) := by
  rw [mul_comm]
  apply card_le_mul_card_image
  intro w hw
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  obtain ⟨x,hx,hf⟩ := mem_image.mp
    (column_fst X I T p (mem_image_of_mem Prod.fst (hr hu)))
  apply le_trans _ ((card_image_le (f:=fun i => ink (T i) p)).trans
    (a₀.cfg.vertex hn a₀.colors_le x))
  apply card_le_card
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (hr hz)
  obtain ⟨hi,ht⟩ := mem_filter.mp hi
  have hx' : (T i).a=x := a₀.cfg.gen.fan_injective (mem_sdiff.mp hp).1 a₀.sub
    (mem_sdiff.mp hp).2 (ht (by simp [Tri.pts])) hx (he.trans hf.symm)
  exact mem_image_of_mem _ (show i ∈ touching I T x from mem_filter.mpr
    ⟨hi,hx' ▸ show (T i).a ∈ (T i).pts by simp [Tri.pts]⟩)

theorem column_old (hn : 6 ≤ P.card) (hp : p ∈ P \ X) (hi : i ∈ contained I T X) :
    (column (contained I T X) T p ∩ base X (T i)).card ≤ (old X p).card*(6*D) := by
  apply (a₀.first_cost hn hp inter_subset_left).trans
  apply Nat.mul_le_mul_right
  exact card_le_card ((image_inter_subset ..).trans
    (inter_subset_inter (column_fst ..) (base_fst (mem_filter.mp hi).2)))

theorem column_shared (hn : 6 ≤ P.card) (hp : p ∈ P \ X) (q : ℂ) :
    (column (contained I T X) T p ∩ column (contained I T X) T q).card ≤
      (shared X p q).card*(6*D) := by
  apply (a₀.first_cost hn hp inter_subset_left).trans
  apply Nat.mul_le_mul_right
  exact card_le_card ((image_inter_subset ..).trans
    (inter_subset_inter (column_fst ..) (column_fst ..)))

end Stage

end CompleteViews

end Directions
