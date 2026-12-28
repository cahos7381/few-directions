module

public import Directions.Reduction.MiddleTiles

/-!
# At most two possible owners of a middle slot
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

/-- A neighboring cut is reserved unless the window is centered at the given edge. -/
def signal (P : Finset ℂ) (h i t c : ℕ) :=
  i<2*h ∧ (∃ p∈P, t∈tiles (P.erase p) h i) ∧
    (i=c ∨ ∀ p∈P, t∈tiles (P.erase p) h i)

theorem Sharp.agree (H : Sharp P h) (ha : signal P h i s l) (hb : signal P h j s l) :
    i=j := by
  obtain ⟨hi,⟨p,hp,hs⟩,h₁⟩ := ha
  obtain ⟨hj,⟨q,hq,ht⟩,h₂⟩ := hb
  rcases h₁ with rfl|h₁
  · rcases h₂ with rfl|h₂
    · rfl
    exact (H.full hp).unique hi hj hs (h₂ p hp)
  exact (H.full hq).unique hi hj (h₁ q hq) ht

def possible (P : Finset ℂ) (h s i : ℕ) :=
  i<2*h ∧ ∃ p∈P, s∈tiles (P.erase p) h i

theorem Sharp.sides (H : Sharp P h) (hs : possible P h s i) :
    signal P h i ((s+1)%(2*h)) s ∨
    signal P h i ((s+(2*h-1))%(2*h)) ((s+(2*h-1))%(2*h)) := by
  obtain ⟨hi,p,hp,hp'⟩ := hs
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp'
  obtain ⟨ht₁,ht₂⟩ := mem_Ico.mp ht
  have hn := H.pos
  have hk := (H.full hp).strict i
  by_cases he : t ≤ i+2*h
  · left
    rw [Nat.mod_add_mod]
    refine ⟨hi,⟨p,hp,mem_image.mpr ⟨t+1,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩⟩,?_⟩
    rcases eq_or_lt_of_le he with he|he
    · left
      rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
    right
    intro q hq
    have := H.tight hp hq i
    exact mem_image.mpr ⟨t+1,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩
  right
  rw [Nat.mod_add_mod,show t+(2*h-1) = t-1 + 2*h by omega,Nat.add_mod_right]
  refine ⟨hi,⟨p,hp,mem_image.mpr ⟨t-1,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩⟩,?_⟩
  rcases eq_or_lt_of_le (show i+2*h+1 ≤ t by omega) with ht|ht
  · left
    rw [←ht,Nat.add_sub_cancel,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
  right
  intro q hq
  have := H.tight hp hq i
  exact mem_image.mpr ⟨t-1,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩

theorem Sharp.two (H : Sharp P h) (ha : possible P h s i)
    (hb : possible P h s j) (hc : possible P h s k) : i=j ∨ i=k ∨ j=k := by
  rcases H.sides ha with h₁|h₁ <;> rcases H.sides hb with h₂|h₂ <;>
    rcases H.sides hc with h₃|h₃ <;>
      first | exact .inl (H.agree h₁ h₂) | exact .inr (.inl (H.agree h₁ h₃)) |
              exact .inr (.inr (H.agree h₂ h₃))

end Median

end Directions
