/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticCollision

/-!
# The large intersection alternative and its energy inequality
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



def occur (X Y : Finset ℂ) (c : ℂ) := X.filter (fun x => c/x∈Y)

structure Rich (n : ℕ) (X Y : Finset ℂ) : Prop where
  left : UnitSet X
  right : UnitSet Y
  lx : X.Nonempty
  ly : Y.Nonempty
  total : X.card+Y.card≤n
  dense : ∀ c∈X*Y, 8*n≤25*(occur X Y c).card

theorem small_or_rich (o : Rows P A M B α β)
    (hn : 500≤P.card) (hm : (codes P).card≤2*P.card+2) :
    (∃ a w h k, Packed P a w h k) ∨ Rich P.card (inverse A) B := by
  by_cases he : ∃ a∈A, ∃ b∈B, 2*(codes P).card+3*(overlap A B (b/a)).card+14≤5*P.card
  · obtain ⟨a,ha,b,hb,h⟩ := he
    exact .inl ⟨a,collision_pack o ha hb h⟩
  right
  refine ⟨inverse_unit o.unA,o.unB,o.left.image _,o.right,by
    rw [inverse_size,o.card];omega,?_⟩
  intro c hc
  obtain ⟨x,hx,b,hb,rfl⟩ := mem_mul.mp hc
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  rw [mul_comm a⁻¹,←div_eq_mul_inv]
  have hd : (overlap A B (b/a)).card ≤ (occur (inverse A) B (b/a)).card := by
    apply card_le_card_of_injOn (·⁻¹) _ inv_injective.injOn
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_image_of_mem _ h₁,by rwa [div_inv_eq_mul]⟩
  push Not at he
  have := he _ ha _ hb
  omega

namespace Rich
variable (o : Rich n X Y)
include o

theorem flip : Rich n Y X := by
  refine ⟨o.right,o.left,o.ly,o.lx,by rw [add_comm];exact o.total,?_⟩
  rw [mul_comm]
  intro c hc
  apply (o.dense _ hc).trans
  apply Nat.mul_le_mul_left
  have h₀ := unit_ne (unit_mul o.left o.right _ hc)
  apply card_le_card_of_injOn (c/·)
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨h₂,by rwa [div_div_cancel₀ h₀]⟩
  intro x _ z _ he
  change c/x=c/z at he
  exact inv_injective (mul_left_cancel₀ h₀ (by rw [div_eq_mul_inv,div_eq_mul_inv] at he;exact he))

theorem count : 8*n≤25*X.card := by
  obtain ⟨x,hx⟩ := o.lx
  obtain ⟨y,hy⟩ := o.ly
  exact (o.dense _ (mul_mem_mul hx hy)).trans (Nat.mul_le_mul_left _ (card_filter_le ..))

theorem energy : (X*Y).card*(8*n)≤25*(X.card*Y.card) := by
  let W := X ×ˢ Y
  let f := fun p : ℂ × ℂ => p.1*p.2
  have ht (c : ℂ) (hc : c∈X*Y) : 8*n≤25*(W.filter (fun p => f p=c)).card := by
    apply (o.dense _ hc).trans
    apply Nat.mul_le_mul_left
    apply card_le_card_of_injOn (fun x => (x,c/x))
    · intro x hx
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,mul_div_cancel₀ _ (unit_ne (o.left _ h₁))⟩
    exact fun _ _ _ _ he => congrArg Prod.fst he
  have hs := sum_le_sum ht
  rw [sum_const,smul_eq_mul,←mul_sum,sum_card_fiberwise_eq_card_filter W (X*Y) f] at hs
  exact hs.trans (Nat.mul_le_mul_left _ (by rw [←card_product];exact card_filter_le ..))

theorem short : 32*(X*Y).card≤25*(X.card+Y.card) := by
  have h₀ := card_pos.mpr o.lx
  apply Nat.le_of_mul_le_mul_right _ (show 0<X.card+Y.card by omega)
  nlinarith [o.energy,Nat.mul_le_mul_left (X*Y).card o.total,
    sq_nonneg ((X.card:ℤ)-Y.card)]

end Rich

end Directions.BandGap.Lift.Drop.Gram.Window
