/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderRadial

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

open Directions.Critical.System

/-! The part of the middle row strictly between the two thresholds
±r/2 is visible through the collinearities of the two outside rows. -/

namespace Rows

variable {A B : Finset ℝ} {f : ℝ → ℝ} {x y u : ℝ} {r m n i j : ℕ}

def head (r : ℕ) (A : Finset ℝ) := A.filter fun x => 2*x < (r:ℝ)

theorem head_halves (hr : 2 ≤ r) (m n : ℕ) :
    head r (halves m n) = halves (min m ((r-1)/2)) (min n (r/2)) := by
  have e (l : ℕ) : 2*((l:ℝ)+1) < r ↔ l < (r-1)/2 := by
    rw [show 2*((l:ℝ)+1)=(↑(2*l+2:ℕ):ℝ) by push_cast;ring,Nat.cast_lt]
    omega
  have u (l : ℕ) : 2*((l:ℝ)+1/2) < r ↔ l < r/2 := by
    rw [show 2*((l:ℝ)+1/2)=(↑(2*l+1:ℕ):ℝ) by push_cast;ring,Nat.cast_lt]
    omega
  ext x
  rw [head,mem_filter,halves,mem_union,halves,mem_union]
  constructor
  · rintro ⟨h|h,hx⟩
    · obtain ⟨l,hl,rfl⟩ := mem_image.mp h
      exact Or.inl (mem_image.mpr ⟨l,mem_range.mpr
        (lt_min (mem_range.mp hl) ((e l).mp hx)),rfl⟩)
    obtain ⟨l,hl,rfl⟩ := mem_image.mp h
    exact Or.inr (mem_image.mpr ⟨l,mem_range.mpr
      (lt_min (mem_range.mp hl) ((u l).mp hx)),rfl⟩)
  rintro (h|h)
  · obtain ⟨l,hl,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := lt_min_iff.mp (mem_range.mp hl)
    exact ⟨Or.inl (mem_image.mpr ⟨l,mem_range.mpr ha,rfl⟩),(e l).mpr hb⟩
  obtain ⟨l,hl,rfl⟩ := mem_image.mp h
  obtain ⟨ha,hb⟩ := lt_min_iff.mp (mem_range.mp hl)
  exact ⟨Or.inr (mem_image.mpr ⟨l,mem_range.mpr ha,rfl⟩),(u l).mpr hb⟩

theorem head_iff (hr : 2 ≤ r) :
    head r (halves m n) = head r (halves i j) ↔
      min m ((r-1)/2) = min i ((r-1)/2) ∧ min n (r/2) = min j (r/2) := by
  rw [head_halves hr,head_halves hr]
  exact ⟨FamilyKey.halves_injective,fun h => by rw [h.1,h.2]⟩

theorem rank_lt (hx : x ∈ A) (hl : x < y) :
    (A.filter (· < x)).card < (A.filter (· < y)).card := by
  apply card_lt_card
  refine ⟨fun z hz => ?_,fun hn => ?_⟩
  · exact mem_filter.mpr ⟨(mem_filter.mp hz).1,lt_trans (mem_filter.mp hz).2 hl⟩
  exact lt_irrefl x (mem_filter.mp (hn (mem_filter.mpr ⟨hx,hl⟩))).2

theorem rank_eq (h : Warp A B f) (hx : x ∈ A) :
    (A.filter (· < x)).card = (B.filter (· < f x)).card := by
  have hi : Set.InjOn f ↑A := h.mono.injOn
  have he : A.image f = B := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr h.maps
    rw [card_image_of_injOn hi,h.card]
  rw [←he,filter_image,card_image_of_injOn (hi.mono (by
    intro z hz;exact (mem_filter.mp hz).1))]
  exact congrArg Finset.card (filter_congr (fun _ hz => h.mono.lt_iff_lt hz hx |>.symm))

theorem fixed (h : Warp A B f) (he : head r A = head r B) (hx : x ∈ A)
    (hl : 2*x < r) : f x = x := by
  have hm : x ∈ B := (mem_filter.mp (show x ∈ head r B by
    rw [←he];exact mem_filter.mpr ⟨hx,hl⟩)).1
  have hh (S : Finset ℝ) : S.filter (· < x) = (head r S).filter (· < x) := by
    ext z
    simp only [head,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,by linarith [h.2]⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have hc := rank_eq h hx
  rw [hh A,he,←hh B] at hc
  rcases lt_trichotomy x (f x) with hu|hu|hu
  · exact ((rank_lt hm hu).ne hc).elim
  · exact hu.symm
  exact ((rank_lt (h.maps x hx) hu).ne hc.symm).elim

theorem tail (h : Warp A B f) (he : head r A = head r B) (hx : x ∈ A)
    (hl : (r:ℝ) ≤ 2*x) : (r:ℝ) ≤ 2*f x := by
  by_contra! ht
  have hm : f x ∈ A := (mem_filter.mp (show f x ∈ head r A by
    rw [he];exact mem_filter.mpr ⟨h.maps x hx,ht⟩)).1
  have eq := h.mono.injOn hm hx (fixed h he hm ht)
  linarith

theorem compare (h : Warp A B f) (he : head r A = head r B) (hx : Middle A x)
    (hu : -(r:ℝ)<u) (hv : u<r) :
    signReal (2*x-u) = signReal (2*f x-u) := by
  rcases hx with rfl|hx|hx
  · rw [h.zero]
  · rcases lt_or_ge (2*x) (r:ℝ) with hl|hl
    · rw [fixed h he hx hl]
    have ht := tail h he hx hl
    rw [signReal_pos.mpr (by linarith : 0<2*x-u),signReal_pos.mpr (by linarith : 0<2*f x-u)]
  rcases lt_or_ge (2*(-x)) (r:ℝ) with hl|hl
  · have ht := fixed h he hx hl
    rw [h.odd,neg_inj] at ht
    rw [ht]
  have ht := tail h he hx hl
  rw [h.odd] at ht
  rw [signReal_neg.mpr (by linarith : 2*x-u<0),signReal_neg.mpr (by linarith : 2*f x-u<0)]

end Rows

end OrderTypes

end Directions.Critical
