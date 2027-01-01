/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalRanks

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Increasing maps on an almost invariant finite list. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

def missed (A : Finset ℝ) (f : ℝ → ℝ) := A.filter fun x => f x ∉ A

def unused (A : Finset ℝ) (f : ℝ → ℝ) := A \ A.image f

def holes (A : Finset ℝ) (f : ℝ → ℝ) := missed A f ∪ unused A f

structure Almost (A : Finset ℝ) (k : ℕ) (f : ℝ → ℝ) : Prop where
  mono : StrictMono f
  few : (missed A f).card ≤ k

def Clear (A : Finset ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∀ y ∈ holes A f, 20 < |(idx A y:ℤ) - (idx A x:ℤ)|

def shift (A : Finset ℝ) (f : ℝ → ℝ) (x : ℝ) : ℤ :=
  (idx A (f x):ℤ) - idx A x

theorem enum_parts (A B : Finset ℝ) (x : ℝ) :
    idx (A \ B) x + idx (A ∩ B) x = idx A x := by
  unfold idx
  have h₁ : (A \ B).filter (· < x) = (A.filter (· < x)) \ B := by ext; simp [and_right_comm]
  have h₂ : (A ∩ B).filter (· < x) = (A.filter (· < x)) ∩ B := by ext; simp [and_right_comm]
  rw [h₁,h₂,card_sdiff_add_card_inter]

namespace Almost

theorem retained (_h : Almost A k f) :
    A ∩ A.image f = (A \ missed A f).image f := by
  ext y
  simp only [mem_inter,mem_image]
  constructor
  · rintro ⟨hy,x,hx,rfl⟩
    exact ⟨x,mem_sdiff.mpr ⟨hx,fun hh => (mem_filter.mp hh).2 hy⟩,rfl⟩
  rintro ⟨x,h,rfl⟩
  obtain ⟨hx,hh⟩ := mem_sdiff.mp h
  exact ⟨of_not_not fun hn => hh (mem_filter.mpr ⟨hx,hn⟩),x,hx,rfl⟩

theorem unused_card (h : Almost A k f) : (unused A f).card = (missed A f).card := by
  have he := card_sdiff_add_card_inter A (A.image f)
  rw [h.retained,card_image_of_injective _ h.mono.injective] at he
  have hh := card_sdiff_add_card_eq_card (show missed A f ⊆ A from filter_subset ..)
  unfold unused
  omega

theorem holes_card (h : Almost A k f) : (holes A f).card ≤ 2*k := by
  apply (card_union_le ..).trans
  rw [h.unused_card]
  have := h.few
  omega

theorem balance (h : Almost A k f) (x : ℝ) :
    shift A f x = (idx (unused A f) (f x):ℤ) - idx (missed A f) x := by
  have he := enum_parts A (A.image f) (f x)
  have hh := enum_parts A (missed A f) x
  have hm : A ∩ missed A f = missed A f := inter_eq_right.mpr (filter_subset ..)
  rw [hm] at hh
  rw [h.retained] at he
  have hd (B : Finset ℝ) : idx (B.image f) (f x) = idx B x := by
    unfold idx
    rw [filter_image,show (B.filter fun y => f y < f x) = B.filter (· < x) from by
      ext y; simp [h.mono.lt_iff_lt],card_image_of_injective _ h.mono.injective]
  rw [hd] at he
  unfold shift unused
  omega

theorem bounded (h : Almost A k f) (x : ℝ) : |shift A f x| ≤ k := by
  have h₁ : idx (unused A f) (f x) ≤ k :=
    (card_filter_le ..).trans (h.unused_card.le.trans h.few)
  have h₂ : idx (missed A f) x ≤ k := (card_filter_le ..).trans h.few
  rw [h.balance,abs_le]
  omega

end Almost

end Directions.Critical
