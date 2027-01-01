/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.TwoLines.TwoStrips
public import Odd31.TwoLines.TwoApex

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace TwoLine

variable {X Y Z L M : Finset ℂ} {p q u v w : ℂ} {A B D E H R' : Finset ℝ} {r s i j k m n : ℕ} {t a' b' c d e : ℝ}

private theorem off_one (hb : Balanced (insert a P) o) (hs : layer t A ⊆ P)
    (h : ∀ z∈P, z.im=t ∨ z.im=o.im) (hn : t≠o.im) : A.card≤1 := by
  rw [←card_layer t A]
  apply singleton_bound hb hs Complex.im Complex.im im_scale im_scale (sub_ne_zero.mpr hn)
  · intro p hp
    rw [sub_im,(mem_layer.mp hp).2]
  · intro p hp
    rw [sub_im,(mem_layer.mp hp).2]
    exact sub_ne_zero.mpr hn
  intro p hp
  rw [sub_im]
  exact (h _ hp).imp (fun e => by rw [e]) sub_eq_zero.mpr

theorem strips_height (ha : 2≤A.card) (hb : 2≤B.card) (hc : Completion (strips A B) a) :
    A.card=B.card := by
  obtain ⟨o,ho,_⟩ := hc.2.center
  have hz (z) (hz : z∈strips A B) : z.im=0 ∨ z.im=1 :=
    (mem_union.mp hz).imp (fun h => (mem_layer.mp h).2) (fun h => (mem_layer.mp h).2)
  rcases lt_trichotomy A.card B.card with h|h|h
  · have he := large_line_centre hc ho (show layer 1 B⊆strips A B from subset_union_right ..)
      (fun _ hp => (mem_layer.mp hp).2) (by rw [card_layer,card_strips];omega)
    have hu := off_one ho (show layer 0 A⊆strips A B from subset_union_left ..)
      (fun z hp => by rw [he];exact hz _ hp) (by simp [he])
    omega
  · exact h
  have he := large_line_centre hc ho (show layer 0 A⊆strips A B from subset_union_left ..)
    (fun _ hp => (mem_layer.mp hp).2) (by rw [card_layer,card_strips];omega)
  have hu := off_one ho (show layer 1 B⊆strips A B from subset_union_right ..)
    (fun z hp => by rw [he];exact (hz _ hp).symm) (by simp [he])
  omega

private theorem reflected (ha : AP A d) (hb : AP B d) (he : A.card=B.card)
    {x c : ℝ} (hx : x∈A)
    (hc : c=value A 0+value B 0+((A.card:ℝ)-1)*d) : c-x∈B := by
  have hi := idx_lt hx
  have hu := hb (A.card-(idx A x+1)) (by omega)
  rw [Nat.cast_sub (by omega)] at hu
  have hv := ha _ hi
  rw [idx_value hx] at hv
  have hh : c-x=value B (A.card-(idx A x+1)) := by
    push_cast at hu
    linarith
  rw [hh]
  exact value_mem (by omega)

theorem strips_symmetric (ha : AP A d) (hb : AP B d) (he : A.card=B.card) :
    HasCentre (strips A B) := by
  let c := value A 0+value B 0+((A.card:ℝ)-1)*d
  let o : ℂ := ⟨c/2,1/2⟩
  refine ⟨o,?_⟩
  intro z hz
  have hr : (o+o-z).re=c-z.re := by simp [o]
  have hi : (o+o-z).im=1-z.im := by norm_num [o]
  rw [strips,mem_union,mem_layer,mem_layer,hr,hi]
  rcases mem_union.mp hz with hz|hz <;> obtain ⟨hz,hh⟩ := mem_layer.mp hz
  · exact Or.inr ⟨reflected ha hb he hz rfl,by rw [hh,sub_zero]⟩
  exact Or.inl ⟨reflected hb ha he.symm hz (by unfold c; rw [he,add_comm (value A 0)]),
    by rw [hh,sub_self]⟩

theorem strips_completion_iff (ha : 2≤A.card) (hb : 2≤B.card) (h : EvenCritical (strips A B)) :
    (∃ a, Completion (strips A B) a) ↔ A.card=B.card := by
  refine ⟨fun ⟨_,hc⟩ => strips_height ha hb hc,?_⟩
  intro he
  obtain ⟨_,_,hx,hy⟩ := strips_ap h ha hb
  obtain ⟨o,ho⟩ := strips_symmetric hx hy he
  exact ⟨o,SymmetricAt.completion ho h⟩


end TwoLine


end Directions.Critical
