module

public import Directions.NearMinimum.RidgeRowsCover

/-!
# A two-way count fills every missing product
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
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

namespace Cover
variable (cv : Cover A' X' W' d)
include cv

theorem upper (hc : W'.card+d ≤ X'.card+s) (ha : a' ∈ A') (hz : a'*x' ∉ W')
    (hb : b' ∈ A') :
    (A'.filter (fun u => b'*x'/u ∈ X')).card ≤ 2*d+(d+s) := by
  let S := A'.filter (fun u => b'*x'/u ∈ X')
  let M := A'.filter (fun u => a'*x'/u ∈ X')
  have hs : (S \ M).card ≤ d+s := by
    apply le_trans _ ((diff_triangle (translate a' X') W' (translate b' X')).trans
      (Nat.add_le_add (cv.left _ ha) (cv.gaps hc hb)))
    apply card_le_card_of_injOn (fun u => a'*(b'*x'/u))
    · intro u hu
      obtain ⟨hu,hne⟩ := mem_sdiff.mp hu
      obtain ⟨hu,hx⟩ := mem_filter.mp hu
      refine mem_sdiff.mpr ⟨mem_translate hx,fun h => hne (mem_filter.mpr ⟨hu,?_⟩)⟩
      change a'*(b'*x'/u) ∈ translate b' X' at h
      rw [show a'*(b'*x'/u)=b'*(a'*x'/u) by
        simp only [div_eq_mul_inv];ac_rfl,mem_translate_self] at h
      exact h
    exact fun _ _ _ _ h => div_right_inj.mp (mul_left_cancel h)
  have ht : (S ∩ M).card ≤ 2*d := (card_le_card inter_subset_right).trans (cv.holes _ hz)
  have := card_sdiff_add_card_inter S M
  change S.card ≤ _
  omega

theorem recover (hc : W'.card+d ≤ X'.card+s) (hl : 4*d+2*s < A'.card) :
    A'*X' ⊆ W' := by
  intro z hz
  obtain ⟨a,ha,x,hx,rfl⟩ := mem_mul.mp hz
  by_contra he
  have ht : A'.card*(A'.card-(d+s)) ≤ A'.card*(2*d+(d+s)) := by
    calc
      _ = ∑ _ ∈ A', (A'.card-(d+s)) := by simp
      _ ≤ ∑ b ∈ A', (A'.filter (fun u => u*x/b ∈ X')).card :=
        sum_le_sum (fun _ hb => cv.lower hc hx hb)
      _ = ∑ u ∈ A', (A'.filter (fun b => u*x/b ∈ X')).card := by
        simp_rw [card_filter]
        rw [sum_comm]
      _ ≤ ∑ _ ∈ A', (2*d+(d+s)) := sum_le_sum (fun _ hb => cv.upper hc ha he hb)
      _ = _ := by simp
  have := Nat.le_of_mul_le_mul_left ht (card_pos.mpr ⟨_,ha⟩)
  omega

theorem size (hl : 6*d ≤ A'.card) (ha : 0<A'.card) : X'.card ≤ W'.card := by
  rcases Nat.eq_zero_or_pos d with h|h
  · obtain ⟨a,ha⟩ := card_pos.mp ha
    have ht := cv.left a ha
    have h₁ := card_sdiff_add_card_inter (translate a X') W'
    rw [card_translate] at h₁
    have h₂ : (translate a X' ∩ W').card ≤ W'.card := card_le_card inter_subset_right
    omega
  by_contra! he
  have hs := cv.recover (by omega : W'.card+d ≤ X'.card+(d-1)) (by omega)
  obtain ⟨a,ha⟩ := card_pos.mp ha
  have ht := card_le_card ((translate_subset_mul ha).trans hs)
  rw [card_translate] at ht
  omega

end Cover

end Board

end CompleteViews

end Directions
