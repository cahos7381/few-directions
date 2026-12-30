module

public import Addenda.Angles.Tangency

/-!
# A common format for the three possible obstructions to uniqueness
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Generic

open Atoms Frequency Tangencies
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}

def conductor : ℕ := 200560490130

/-- A finite set with no short homogeneous relation up to the indicated roots of unity. -/
structure Dissociated (Y : Finset ℂ) (m : ℕ) : Prop where
  size : Y.card = m
  free : ∀ e : ℂ → ℤ, (∀ y ∈ Y, -16 ≤ e y ∧ e y ≤ 16) → (∑ y ∈ Y, e y) = 0 →
    (∏ y ∈ Y, y ^ e y) ^ conductor = 1 → ∀ y ∈ Y, e y = 0

abbrev Independent (Y : Finset ℂ) := Dissociated Y 4

structure Tile (h : ℕ) (p : ℂ) (X : Finset ℂ) (r : ℂ) (W : ℂ → ℕ) : Prop where
  sub : X ⊆ roots h
  base : r ∈ roots h
  pos : X.Nonempty
  nz : ∀ x ∈ X, 0 < W x
  weight : ∑ x ∈ X, W x ≤ 4
  full : ∑ a ∈ marks X, bill p r W a = 0
  proper : ∀ S ⊆ marks X, 0 < S.card → S.card < (marks X).card →
    ∑ a ∈ S, bill p r W a ≠ 0

theorem single (hh : 0 < h) (hv : Even h) (hp : p ∈ roots h) :
    Tile h p {1} (-p) (fun _ => 1) := by
  have h₁ : (1:ℂ) ∈ roots h := (mem_roots hh).mpr (one_pow h)
  refine ⟨singleton_subset_iff.mpr h₁,Moving.neg_root hh hv hp,singleton_nonempty _,by simp,
    by simp,?_,?_⟩
  · simp [marks,bill,Atoms.val,mon]
  intro S hs hn ht
  rw [mark_size,card_singleton] at ht
  obtain ⟨⟨x,b⟩,rfl⟩ := card_eq_one.mp (show S.card=1 by omega)
  have he : x = 1 := mem_singleton.mp (mem_marks.mp (hs (mem_singleton_self _)))
  cases b <;> simp [bill,Atoms.val,mon,he,unit_ne (roots_unit hh hp)]

theorem plain (hh : 0 < h) (hx : X ⊆ roots h) (q : Regular X p) :
    Tile h p X (productOf X) (fun _ => 1) := by
  refine ⟨hx,products hh hx,card_pos.mp (by rw [q.size];decide),by simp,by simp [q.size],
    by simpa [bill] using q.full,?_⟩
  intro S hs hn ht
  rw [mark_size,q.size] at ht
  simpa [bill] using q.minimal hs hn ht

theorem weighted (hx : X ⊆ roots h) (hr : r ∈ roots h) (q : Packet X p r W) :
    Tile h p X r W := by
  have hw := q.weight
  simp only [marks,sum_product,Fintype.sum_bool] at hw
  refine ⟨hx,hr,?_,fun x hs => q.positive (x,true) (mem_marks.mpr hs),?_,q.full,
    fun _ hs hn ht => q.minimal hs hn ht⟩
  · by_contra he
    simp [not_nonempty_iff_eq_empty.mp he] at hw
  rw [Finset.sum_add_distrib] at hw
  omega

end Generic

end Trace

end Directions
