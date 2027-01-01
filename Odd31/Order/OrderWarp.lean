/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderRelation

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

open Directions.Critical.System

/-! Odd changes of scale on one axis. A finite strictly ordered list can
always be sent to another of the same length. -/

variable {A B C : Finset ℝ} {f g : ℝ → ℝ} {x y : ℝ}

structure Warp (A B : Finset ℝ) (f : ℝ → ℝ) : Prop where
  source : Pos A
  target : Pos B
  card : A.card = B.card
  odd : Function.Odd f
  maps : ∀ x ∈ A, f x ∈ B
  mono : StrictMonoOn f ↑A

theorem sign_diff (h : x < y ↔ f x < f y) (k : y < x ↔ f y < f x) :
    signReal (x-y) = signReal (f x-f y) := by
  simp only [signReal,sub_pos,sub_neg,h,k]

namespace Warp

theorem zero (h : Warp A B f) : f 0 = 0 := by
  have ht := h.odd 0
  rw [neg_zero] at ht
  linarith

theorem pos (h : Warp A B f) (hx : x ∈ A) : 0 < f x :=
  h.target _ (h.maps x hx)

theorem map_middle (h : Warp A B f) (hx : Middle A x) : Middle B (f x) := by
  rcases hx with rfl|hx|hx
  · exact Or.inl h.zero
  · exact Or.inr (Or.inl (h.maps _ hx))
  exact Or.inr (Or.inr (by rw [←h.odd];exact h.maps _ hx))

theorem mono_middle (h : Warp A B f) (hx : Middle A x) (hy : Middle A y)
    (hl : x < y) : f x < f y := by
  rcases hx with rfl|hx|hx
  · rw [h.zero]
    rcases hy with rfl|hy|hy
    · exact (lt_irrefl _ hl).elim
    · exact h.pos hy
    linarith [h.source _ hy]
  · have hp := h.source _ hx
    rcases hy with rfl|hy|hy
    · linarith
    · exact h.mono hx hy hl
    linarith [h.source _ hy]
  have hp := h.pos hx
  rw [h.odd] at hp
  rcases hy with rfl|hy|hy
  · rw [h.zero]
    linarith
  · linarith [h.pos hy]
  have hh := h.mono hy hx (neg_lt_neg hl)
  rw [h.odd,h.odd] at hh
  exact neg_lt_neg_iff.mp hh

theorem lt (h : Warp A B f) (hx : Middle A x) (hy : Middle A y) :
    x < y ↔ f x < f y := by
  refine ⟨h.mono_middle hx hy,fun e => ?_⟩
  rcases lt_trichotomy x y with he|he|he
  · exact he
  · exact (e.ne (congrArg f he)).elim
  exact (e.not_gt (h.mono_middle hy hx he)).elim

theorem equal (h : Warp A B f) (hx : Middle A x) (hy : Middle A y) :
    f x = f y ↔ x=y := by
  refine ⟨fun he => le_antisymm (not_lt.mp ?_) (not_lt.mp ?_),congrArg f⟩
  · exact fun hyx => ((h.lt hy hx).mp hyx).ne he.symm
  exact fun hxy => ((h.lt hx hy).mp hxy).ne he

theorem sign (h : Warp A B f) (hx : Middle A x) (hy : Middle A y) :
    signReal (x-y) = signReal (f x-f y) :=
  sign_diff (h.lt hx hy) (h.lt hy hx)

theorem refl (hp : Pos A) : Warp A A id := ⟨hp,hp,rfl,fun _ => rfl,fun _ h => h,
  fun _ _ _ _ h => h⟩

def extend (e : A ≃o B) (x : ℝ) : ℝ :=
  if hx : x ∈ A then e ⟨x,hx⟩ else if hy : -x ∈ A then - (e ⟨-x,hy⟩).val else 0

theorem extend_pos (e : A ≃o B) (hx : x ∈ A) : extend e x = e ⟨x,hx⟩ := by
  rw [extend,dite_eq_left hx]

theorem of_iso (ha : Pos A) (hb : Pos B) (e : A ≃o B) : Warp A B (extend e) := by
  have hc : A.card = B.card := by simpa using Fintype.card_congr e.toEquiv
  refine ⟨ha,hb,hc,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ A
    · have hn : -x ∉ A := fun hm => by linarith [ha x hx,ha _ hm]
      rw [extend_pos e hx]
      simp [extend,hn,hx]
    by_cases hn : -x ∈ A
    · rw [extend_pos e hn]
      simp [extend,hx,hn]
    simp [extend,hx,hn]
  · intro x hx
    rw [extend_pos e hx]
    exact (e ⟨x,hx⟩).property
  intro x hx y hy hxy
  rw [extend_pos e hx,extend_pos e hy]
  exact e.strictMono (show (⟨x,hx⟩ : A) < ⟨y,hy⟩ from hxy)

theorem exists_of_card (ha : Pos A) (hb : Pos B) (hc : A.card = B.card) :
    ∃ f, Warp A B f :=
  ⟨_,of_iso ha hb ((A.orderIsoOfFin hc).symm.trans (B.orderIsoOfFin rfl))⟩

end Warp

end OrderTypes

end Directions.Critical
