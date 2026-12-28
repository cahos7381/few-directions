module

public import Directions.NearMinimum.GapRowsUpper
public import Directions.NearMinimum.ShortRowsThirds

/-!
# Doubling anchors when the polygon is even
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

variable {G : Type*} [CommGroup G] {α β γ δ : G}

namespace Library
open RimRows ManyRim
variable {L₀ L₁ : Finset Tri} {h : ℕ}

open Board

theorem copy_anchors (hn : 0<n) (hs : B ⊆ poly n) (hi : Set.InjOn (fun x : ℂ => x^2) ↑B)
    (hw : ∀ a ∈ B, S ⊆ excluded a u v) :
    ∃ A, A ⊆ poly n ∧ A.card=ways n * B.card ∧ ∀ a ∈ A, S ⊆ excluded a u v := by
  have h₀ : 0<ways n := by unfold ways;split <;> decide
  have hd : ways n ∣ n := by
    unfold ways
    split
    next he => exact even_iff_two_dvd.mp he
    exact one_dvd n
  have ht : ways n ∣ 2 := by unfold ways;split <;> decide
  have hp (x : ℂ) (h : x ∈ poly (ways n)) : x^2=1 :=
    (mem_roots (by decide : 0<2)).mp (divides h₀ (by decide) ht h)
  let f (e : ℂ × ℂ) := e.1*e.2
  have he (e) (h : e ∈ poly (ways n) ×ˢ B) : (f e)^2=e.2^2 := by
    rw [show f e=e.1*e.2 from rfl,mul_pow,hp _ (mem_product.mp h).1,one_mul]
  have hin : Set.InjOn f ↑(poly (ways n) ×ˢ B) := by
    intro e he' d hd' h
    have h₁ := (mem_product.mp he').2
    have h₂ := (mem_product.mp hd').2
    have h₃ : e.2=d.2 := hi h₁ h₂ (by dsimp only;rw [←he _ he',←he _ hd',h])
    refine Prod.ext ?_ h₃
    apply mul_right_cancel₀ (unit_ne (roots_unit hn (hs h₁)))
    exact h.trans (congrArg (d.1 * ·) h₃.symm)
  refine ⟨(poly (ways n) ×ˢ B).image f,image_subset_iff.mpr ?_,?_,?_⟩
  · intro e h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    exact mul_mem_roots hn (divides h₀ hn hd h₁) (hs h₂)
  · rw [card_image_of_injOn hin,card_product,card_roots h₀]
  intro a ha
  obtain ⟨e,he',rfl⟩ := mem_image.mp ha
  unfold excluded
  rw [he e he']
  exact hw _ (mem_product.mp he').2

theorem basic_piece (hn : 0<n) (hu : u ∈ poly n) (hv : v ∈ poly n)
    (h₁ : u≠1) (h₂ : v≠1) (h₃ : u≠v)
    (hs : B ⊆ poly n) (hi : Set.InjOn (fun x : ℂ => x^2) ↑B) (hz : S ⊆ poly n)
    (hw : ∀ a ∈ B, S ⊆ excluded a u v) :
    ∃ A, A.card=ways n * B.card ∧ (∀ a ∈ A, (shapeRow u v a).Proper (poly n)) ∧
      (charted (poly n) (orbit u v A)).card+S.card ≤ n := by
  obtain ⟨A,ha,hc,hh⟩ := copy_anchors hn hs hi hw
  have ht (x) (h : x ∈ A) := legal hn hu hv (ha h) h₁ h₂ h₃
  exact ⟨A,hc,ht,count hn ht (Subset.refl _) hz hh⟩

end Library

end CompleteViews

end Directions
