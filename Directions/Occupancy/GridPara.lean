module

public import Directions.Occupancy.GridOpen

/-!
# Two samples from a translated parabolic fan
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Strips

open Grid
open scoped Pointwise

variable {P A : Finset ℂ} {p : ℂ} {u v : ℝ} {a b i : Pt}

def Pole (p : ℂ) (i a : Pt) :=
  (a.2-a.1-(i.2-i.1+p.re))*(a.1-(i.1+p.re)) = p.re^2-p.im

theorem Pole.den (hp : ¬Par p) (h : Pole p i a) : a.1-(i.1+p.re) ≠ 0 := by
  intro he
  unfold Pole at h
  rw [he,mul_zero] at h
  exact hp (sub_eq_zero.mp h.symm).symm

theorem Pole.sample (hp : ¬Par p) (h : Pole p i a) :
    (⟨-2*i.1+i.2,i.1^2-p.im-i.2*(i.1+p.re),i.1+p.re⟩ : Parabolic).At a := by
  refine ⟨h.den hp,?_⟩
  unfold Pole at h
  dsimp
  linear_combination h

theorem Pole.pair (hp : ¬Par p) (I : Finset Pt) : TwoPerPair (Pole p) I := by
  intro a b hn J _ h
  let f (i : Pt) := i.1+p.re
  have hi : Set.InjOn f ↑J := by
    intro i hi j hj he
    have h₁ := (h i hi).1
    have h₂ := (h j hj).1
    have hf : i.1 = j.1 := add_right_cancel he
    refine Prod.ext hf ?_
    have hd := h₁.den hp
    unfold Pole at h₁ h₂
    rw [←hf] at h₂
    apply mul_right_cancel₀ hd
    linear_combination h₂-h₁
  rw [←card_image_of_injOn hi]
  let C := a.2-a.1-(b.2-b.1)
  let D := p.re^2-p.im
  have he (t) (ht : t ∈ J.image f) :
      C*t^2 + (-(a.1+b.1)*C)*t + (C*a.1*b.1-D*(b.1-a.1)) = 0 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨h₁,h₂⟩ := h i hi
    unfold Pole at h₁ h₂
    unfold C D f
    linear_combination (b.1-(i.1+p.re))*h₁ - (a.1-(i.1+p.re))*h₂
  by_contra! hc
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hc
  obtain ⟨hu,_,hv⟩ := quadratic_vanish hxy hxz hyz (he x hx) (he y hy) (he z hz)
  have hd : D ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  rw [hu,zero_mul,zero_mul,zero_sub,neg_eq_zero] at hv
  have ht := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left hd)
  apply hn
  unfold C at hu
  exact Prod.ext ht.symm (by linarith)

theorem parabola (hg : General P) (hs : A ⊆ P) (ha : ∀ x ∈ A, Par x)
    (hn : 55000 ≤ A.card) (hm : 1000*(codes P).card ≤ 2174*A.card)
    (hp : p ∈ P) (he : ¬Par p) : False := by
  let U := A.image re
  have hi : Set.InjOn re ↑A := fun _ hx _ hy => (ha _ hx).eq (ha _ hy)
  have hc : U.card = A.card := card_image_of_injOn hi
  refine unbounded hg hs hn hm hp (fun h => he (ha _ h)) ((para_lower ha).trans (by omega))
    hi re hi (·+·) chart (U+U) (fun _ hx _ hy => (ha _ hx).slope (ha _ hy))
    ?_ (fun _ hd => SecondGrid.para_chord ha hd) (fun _ _ => add_right_injective _)
    ?_ (Pole p) ?_ ?_ (Pole.pair he _)
  · intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact ⟨u,hu,v,hv,rfl⟩
  · intro hk
    obtain ⟨B,hb,hb',ht⟩ := small_sum_axis (show U.Nonempty from card_pos.mp (by omega)) hk
    exact ⟨_,hb,hb',_,ht,fun _ h _ h' => add_mem_add h h'⟩
  · intro t ht hne _ u _ v _
    have hh := (SecondGrid.shift_at (p := p) (ha _ ht) u v hne).eq
    simp only [SecondGrid.shift] at hh
    unfold Pole
    dsimp
    linear_combination hh
  exact fun i _ h => para (fun _ hx => (h _ hx).sample he)

end Strips

end Directions
