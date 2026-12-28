module

public import Directions.NearMinimum.ExtraRowsChoose

/-!
# Each external column meets any row in a small set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}
namespace Stage
variable (a₀ : Stage P X I T D Q)
include a₀

theorem any_row (hn : 6 ≤ P.card) (hd : 0<D) (hm : minimum Q D H ≤ P.card)
    (hi : i ∈ I) (hp : p ∈ (P \ X).erase 0) :
    H*(column (contained I T X) T p ∩ base X (T i)).card ≤ P.card := by
  obtain ⟨x,hx,hx',he⟩ := different_axis a₀.cfg.gen (a₀.cfg.proper i hi) (mem_erase.mp hp).1
  have h := project (I:=I) (T:=T) (p:=p) a₀.cfg.gen (a₀.cfg.proper i hi) a₀.sub hx
  obtain ⟨h₁,h₂⟩ := a₀.separation hn hd hm
  by_cases ha : x ∈ X
  · apply le_trans _ (h₁ p hp)
    apply Nat.mul_le_mul_left
    apply h.trans
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by omega : 0<6*D))
    apply card_le_card
    apply inter_subset_inter (Subset.refl _)
    intro w hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    obtain ⟨hy,hz⟩ := mem_sdiff.mp hy
    exact code_sub_mem hy ha (fun e => hz (e.symm ▸ hx))
  have hu := mem_erase.mpr ⟨hx',mem_sdiff.mpr ⟨Tri.mem (a₀.cfg.proper i hi) hx,ha⟩⟩
  apply le_trans _ (h₂ p hp x hu he)
  apply Nat.mul_le_mul_left
  apply h.trans
  exact (card_le_card (inter_subset_inter (Subset.refl _) (image_mono _ sdiff_subset))).trans
    (Nat.le_mul_of_pos_right _ (by omega))

theorem base_lower (hi : i ∈ I) : X.card ≤ (base X (T i)).card+3 := by
  have he : Set.InjOn (ink (T i)) ↑(X \ (T i).pts) := by
    intro x hx y hy h
    obtain ⟨hx,h₁⟩ := mem_sdiff.mp hx
    obtain ⟨hy,h₂⟩ := mem_sdiff.mp hy
    exact rays_inj a₀.cfg.gen (a₀.cfg.proper _ hi) (a₀.sub hx) (a₀.sub hy) h₁ h₂
      ((ink_eq h₁ h₂).mpr h)
  rw [base,card_image_of_injOn he,←card_sdiff_add_card_inter X (T i).pts]
  exact Nat.add_le_add_left ((card_le_card inter_subset_right).trans_eq
    (Tri.card (a₀.cfg.proper _ hi))) _

end Stage

end CompleteViews

end Directions
