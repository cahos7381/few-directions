module

public import Directions.Reduction.MiddleCritical

/-!
# Deleting a single label at a projection cut
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Median

open scoped Classical
open Wiring Ungar
variable {P Q A B V : Finset ℂ} {x y z p q a b c : ℂ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

theorem Sharp.tick_del (H : Sharp P h) (hp : p∈P) (x y : ℂ) :
    tick (P.erase p) x y = tick P x y := by
  unfold tick
  rw [H.slopes_del hp]

theorem Sharp.slot_del (H : Sharp P h) (hp : p∈P) (hx : x∈P) (i : ℕ) :
    slot (P.erase p) i x + (if slot P i p < slot P i x then 1 else 0) = slot P i x := by
  have he : Wiring.lower (P.erase p) i x = (Wiring.lower P i x).erase p := by
    ext y
    simp only [Wiring.lower,mem_filter,mem_erase,and_assoc]
    simp only [precedes,H.tick_del hp]
  simp only [H.proj.iff hp hx]
  unfold slot
  rw [he]
  split
  next h => exact card_erase_add_one (mem_filter.mpr ⟨hp,h⟩)
  next h => rw [erase_eq_of_notMem (show p ∉ Wiring.lower P i x from fun hm => h (mem_filter.mp hm).2),add_zero]

def promote (A : Finset ℂ) (x p : ℂ) := if p∈A then insert x (A.erase p) else A

theorem promote_mem :
    x∈promote A a p ↔ (x∈A ∧ x≠p) ∨ (x=a ∧ p∈A) := by
  by_cases hp : p∈A
  · simp [promote,hp,or_comm,and_comm]
  simp only [promote,hp,ite_false,and_false,or_false]
  exact ⟨fun h => ⟨h,fun e => hp (e ▸ h)⟩,And.left⟩

theorem Sharp.bottom_del (H : Sharp P h) (hp : p∈P) (ha : a∈P) (he : slot P i a = h) :
    bottom (P.erase p) h (slot (P.erase p) i) = promote (bottom P h (slot P i)) a p := by
  ext x
  rw [promote_mem]
  simp only [bottom,mem_filter,mem_erase,hp,true_and]
  by_cases hx : x∈P
  · have h₁ := H.slot_del hp hx i
    have h₂ : x=a ↔ slot P i x=h :=
      ⟨fun e => e ▸ he,fun h => (H.proj.board i).inj hx ha (h.trans he.symm)⟩
    have h₃ : x=p ↔ slot P i p=slot P i x :=
      ⟨fun e => by rw [e],fun h => (H.proj.board i).inj hx hp h.symm⟩
    simp only [hx,true_and,and_true,h₂,ne_eq,h₃]
    split at h₁ <;> omega
  have hxa : x ≠ a := fun e => hx (e.symm ▸ ha)
  simp [hx,hxa]

end Median

end Directions
