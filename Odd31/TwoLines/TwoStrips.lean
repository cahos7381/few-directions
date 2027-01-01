/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.TwoLines.TwoDifferences

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace TwoLine

variable {X Y Z L M : Finset ℂ} {p q u v w : ℂ} {A B D E H R' : Finset ℝ} {r s i j k m n : ℕ} {t a' b' c d e : ℝ}

def strips (A B : Finset ℝ) := layer 0 A ∪ layer 1 B

@[simp] theorem card_strips (A B : Finset ℝ) : (strips A B).card=A.card+B.card := by
  have hd : Disjoint (layer 0 A) (layer 1 B) := by
    apply disjoint_left.mpr
    intro z hz hw
    exact zero_ne_one ((mem_layer.mp hz).2.symm.trans (mem_layer.mp hw).2)
  rw [strips,card_union_of_disjoint hd,card_layer,card_layer]

theorem strips_angle {a b : ℝ} (ha : a∈A) (hb : b∈B) :
    b-a∈angles (strips A B) :=
  mem_angles.mpr ⟨_,mem_union_right _ (point 1 hb),_,mem_union_left _ (point 0 ha),
    one_ne_zero,by simp [angle]⟩

theorem strips_ap (h : EvenCritical (strips A B)) (ha : 2≤A.card) (hb : 2≤B.card) :
    ∃ d : ℝ, 0<d ∧ AP A d ∧ AP B d := by
  have hh : code 1 ∈ codes (strips A B) := horizontal (subset_union_left ..) ha
  exact (show Differences A B (angles (strips A B)) from
    ⟨fun _ hx _ hy => strips_angle hx hy,by rw [angles_exact hh,h.exact_count,card_strips]⟩
    ).structure_ap ha hb

private theorem diff_cover (ha : AP A d) (hb : AP B d) {a b : ℝ} (hx : a∈A) (hy : b∈B) :
    b-a ∈ (range (A.card+B.card-1)).image (fun i : ℕ =>
      value B 0-value A 0 + ((i:ℝ)+1-A.card)*d) := by
  have := idx_lt hx
  have := idx_lt hy
  refine mem_image.mpr ⟨idx B b+(A.card-(idx A a+1)),mem_range.mpr (by omega),?_⟩
  have hv := ha _ (idx_lt hx)
  have hw := hb _ (idx_lt hy)
  rw [idx_value hx] at hv
  rw [idx_value hy] at hw
  rw [Nat.cast_add,Nat.cast_sub (by omega)]
  push_cast
  linarith

theorem strips_even (ha : 2≤A.card) (hb : B.Nonempty) (hn : Even (A.card+B.card))
    (hx : AP A d) (hy : AP B d) : EvenCritical (strips A B) := by
  obtain ⟨b,hb⟩ := hb
  refine ⟨noncollinear (subset_union_left ..) ha (mem_union_right _ (point 1 hb)) one_ne_zero,
    by rwa [card_strips],?_⟩
  let D := (range (A.card+B.card-1)).image (fun i : ℕ =>
    value B 0-value A 0 + ((i:ℝ)+1-A.card)*d)
  have hs : angles (strips A B) ⊆ D := by
    intro t ht
    obtain ⟨x,hx',y,hy',he,rfl⟩ := mem_angles.mp ht
    rcases mem_union.mp hx' with h₁|h₁ <;> rcases mem_union.mp hy' with h₂|h₂ <;>
      obtain ⟨h₁,h₃⟩ := mem_layer.mp h₁ <;> obtain ⟨h₂,h₄⟩ := mem_layer.mp h₂
    · exact (he (h₃.trans h₄.symm)).elim
    · rw [angle_swap]
      simpa [angle,h₃,h₄,D] using diff_cover hx hy h₁ h₂
    · simpa [angle,h₃,h₄,D] using diff_cover hx hy h₂ h₁
    exact (he (h₃.trans h₄.symm)).elim
  have hc : D.card ≤ A.card+B.card-1 := card_image_le.trans (card_range _).le
  have hu := angles_upper (strips A B)
  have := card_le_card hs
  rw [card_strips]
  omega

theorem strips_critical_iff (ha : 2≤A.card) (hb : 2≤B.card) :
    EvenCritical (strips A B) ↔ Even (A.card+B.card) ∧ ∃ d : ℝ, 0<d ∧ AP A d ∧ AP B d := by
  refine ⟨fun h => ⟨by simpa using h.even,strips_ap h ha hb⟩,?_⟩
  rintro ⟨hn,d,_,hx,hy⟩
  exact strips_even ha (card_pos.mp (by omega)) hn hx hy


end TwoLine


end Directions.Critical
