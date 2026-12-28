module

public import Directions.Reduction.VistaLog

/-!
# A quantitative comparison when only nearby roots may mark points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Vista

open scoped Classical
open Wiring Jet Polynomial
variable {P A : Finset ℂ} {x y z p q a b t u v : ℂ} {n m k h : ℕ}
  {W : ℂ → ℝ[X]} {Z F G : ℂ[X]}
variable {Q R : ℝ[X][X]}
variable {T : Multiset (Option ℂ)} {f : ℂ → ℂ} {g : Option ℂ → ℂ}
  {r : ℝ} {φ : Option ℂ → ℝ}


def near (T : Multiset (Option ℂ)) (f : ℂ → ℂ) (g : Option ℂ → ℂ) (r : ℝ) :=
  (T.toFinset.filter fun w => distTo (f (g w)) w ≤ r).image g

theorem near_sub (hg : Nearest P f g) : near T f g r ⊆ P := by
  intro a ha
  obtain ⟨w,-,rfl⟩ := mem_image.mp ha
  exact (hg w).1

theorem safe (hg : Nearest P f g) (hx : x ∈ P \ near T f g r)
    {w : Option ℂ} (hw : w ∈ T) :
    r < distTo (f x) w ∨ (g w ∈ P ∧ x ≠ g w ∧ chord (f x) (f (g w)) ≤ 2*distTo (f x) w) := by
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨hm,h⟩ := hg w
  by_cases he : distTo (f (g w)) w ≤ r
  · right
    refine ⟨hm,fun ha => hx' (mem_image.mpr
      ⟨w,mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hw,he⟩,ha.symm⟩),?_⟩
    exact (through _ _ w).trans (by linarith [h _ hx])
  left
  exact (lt_of_not_ge he).trans_le (h _ hx)

theorem near_sum (hφ : ∀ w, 0 ≤ φ w)
    (hl : ∀ y w, |φ (some y)-φ w| ≤ distTo y w) (hr : 0 ≤ r)
    (f : ℂ → ℂ) (g : Option ℂ → ℂ) (T : Multiset (Option ℂ)) :
    (∑ y ∈ near T f g r, φ (some (f y))) ≤ (T.map φ).sum + T.card*r := by
  induction T using Multiset.induction_on with
  | empty => simp [near]
  | @cons w T ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    by_cases hw : distTo (f (g w)) w ≤ r
    · have he : near (w ::ₘ T) f g r = insert (g w) (near T f g r) := by
        rw [near,near,Multiset.toFinset_cons,filter_insert,ite_eq_left hw,image_insert]
      rw [he]
      by_cases hx : g w ∈ near T f g r
      · rw [insert_eq_of_mem hx];linarith [hφ w]
      rw [sum_insert hx]
      linarith [(abs_le.mp (hl (f (g w)) w)).2]
    have he : near (w ::ₘ T) f g r = near T f g r := by
      rw [near,near,Multiset.toFinset_cons,filter_insert,ite_eq_right hw]
    rw [he]
    linarith [hφ w]

theorem marked_sum (hg : Nearest P f g) (hφ : ∀ w, 0 ≤ φ w ∧ φ w ≤ 1)
    (hl : ∀ y w, |φ (some y)-φ w| ≤ distTo y w) (hr : 0 ≤ r)
    (T : Multiset (Option ℂ)) :
    (∑ y ∈ P, φ (some (f y))) - (T.map φ).sum ≤
      T.card*r + ((P \ near T f g r).card : ℝ) := by
  have hh : ∑ y ∈ (P \ near T f g r), φ (some (f y)) ≤
      ∑ _y ∈ (P \ near T f g r), (1:ℝ) := sum_le_sum (fun _ _ => (hφ _).2)
  rw [sum_const,nsmul_eq_mul,mul_one] at hh
  rw [← sum_sdiff (near_sub (T:=T) (r:=r) hg)]
  linarith only [hh,near_sum (fun w => (hφ w).1) hl hr f g T]

theorem closeness (hg : Nearest P f g) (hφ : ∀ w, 0 ≤ φ w ∧ φ w ≤ 1)
    (hl : ∀ y w, |φ (some y)-φ w| ≤ distTo y w) (hr : 0 ≤ r)
    (ht : T.card ≤ P.card) :
    |(∑ y ∈ P, φ (some (f y))) - (T.map φ).sum| ≤
      T.card*r + ((P \ near T f g r).card : ℝ) := by
  refine abs_le.mpr ⟨?_,marked_sum hg hφ hl hr T⟩
  have h' (w) : 0 ≤ 1-φ w ∧ 1-φ w ≤ 1 := by
    constructor <;> linarith [hφ w]
  have hl' (y) (w) : |(1-φ (some y))-(1-φ w)| ≤ distTo y w := by
    rw [show 1-φ (some y)-(1-φ w) = -(φ (some y)-φ w) by ring,abs_neg]
    exact hl _ _
  have hm := marked_sum hg h' hl' hr T
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,Multiset.sum_map_sub,
    Multiset.map_const',Multiset.sum_replicate,nsmul_eq_mul,mul_one] at hm
  linarith only [hm,show (T.card:ℝ) ≤ P.card by exact_mod_cast ht]

end Vista

end Directions
