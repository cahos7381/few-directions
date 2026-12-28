module

public import Directions.Conic.FormSplit

/-!
# An orbit avoiding the two neighbouring labels cannot close up
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


def products (A : Finset ℂ) := (codes A).image (-·)

theorem prod_card (A : Finset ℂ) : (products A).card=(codes A).card :=
  card_image_of_injective _ neg_injective

theorem mem_products (hu : UnitSet A) :
    z∈products A ↔ ∃ x∈A, ∃ y∈A, x≠y ∧ x*y=z := by
  constructor
  · intro hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_codes.mp hv
    exact ⟨_,hx,_,hy,hn,by rw [code_chord (hu _ hx) (hu _ hy) hn,neg_neg]⟩
  rintro ⟨x,hx,y,hy,hn,rfl⟩
  exact mem_image.mpr ⟨_,code_sub_mem hx hy hn,by rw [code_chord (hu _ hx) (hu _ hy) hn,neg_neg]⟩

def Barrier (A : Finset ℂ) (g s t : ℂ) :=
  ∀ R⊆products A, R.Nonempty → s∉R → t∉R → (∀ z∈R, g*z∈R) → False

theorem tilt (hP : Regular P) (ha : At P i a) (hb : At P (i+1) b) (F : PlaneMap) :
    ∃ f : ℂ → ℝ, ∀ z∈products (P.image F), z≠(label F a : ℂ) → z≠(label F b : ℂ) →
      f z < f (z/jump F a b) := by
  refine ⟨fun z => value (vec F a) (vec F b) (z/(label F a : ℂ)),?_⟩
  intro z hz h₁ h₂
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  obtain ⟨j,c,hc,rfl⟩ := represented hP hu
  rw [label_val] at h₁ h₂
  have hl : c≠a := fun e => h₁ (by rw [e])
  have hr : c≠b := fun e => h₂ (by rw [e])
  dsimp only
  have hx := (label F a).ne_zero
  have hy := (label F b).ne_zero
  rw [jump,Units.val_div_eq_div_val,
    show -phase F c/((label F b : ℂ)/label F a)/label F a=(-phase F c)/(label F b : ℂ) by field_simp,
    label_val,label_val,neg_div_neg_eq,neg_div_neg_eq]
  exact increase F (ha.less hb (by omega)) (ha.outer hb hc hl hr)

theorem barriers (hP : Regular P) (ha : At P i a) (hb : At P (i+1) b) (F : PlaneMap) :
    Barrier (P.image F) (jump F a b) (label F a) (label F b) ∧
    Barrier (P.image F) (jump F b a) (label F b) (label F a) := by
  obtain ⟨f,hf⟩ := tilt hP ha hb F
  have hn : jump F a b≠0 := (label F b/label F a).ne_zero
  constructor
  · intro R hr he hs ht hm
    obtain ⟨z,hz,hl⟩ := R.exists_min_image f he
    have hu := hm _ hz
    have hi := hf _ (hr hu) (fun e => hs (e ▸ hu)) (fun e => ht (e ▸ hu))
    rw [mul_div_cancel_left₀ _ hn] at hi
    exact hi.not_ge (hl _ hu)
  intro R hr he ht hs hm
  obtain ⟨z,hz,hl⟩ := R.exists_max_image f he
  have hi := hf z (hr hz) (fun e => hs (e ▸ hz)) (fun e => ht (e ▸ hz))
  have hj : z/jump F a b=jump F b a*z := by
    rw [div_eq_mul_inv,jump,jump,Units.val_div_eq_div_val,Units.val_div_eq_div_val,
      inv_div,mul_comm]
  rw [hj] at hi
  exact hi.not_ge (hl _ (hm _ hz))

end Turn.Shapes

end Directions
