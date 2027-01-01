/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderFrame

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

open Directions.Critical.System

/-! A frame recovers the low middle radii from mixed triples. If one
also knows the parallel pairs, each chain then continues in unit steps. -/

namespace Rows

open Complex

variable {r m n i j : ℕ} {u v d : ℝ} {f : ℂ → ℂ}

def shift (f : ℂ → ℂ) (u : ℝ) := (f (u • (1:ℂ))).re

def UnitRow (r : ℕ) (f : ℂ → ℂ) (d : ℝ) : Prop :=
  ∀ a : ℕ, a<r → (f (spoke a)).re = (f (spoke 0)).re + d*a

namespace Frame

variable (h : Frame r m n i j f)
include h

theorem shift_zero : shift f 0 = 0 := by rw [shift,zero_smul,h.map.fixed];rfl

theorem shift_head (hh : UnitRow r f d) {a : ℕ} (ha : a<r) (hu : Middle (halves m n) u)
    (he : 2*u=a) : shift f u = d*u := by
  have hm := admits r m n hu
  have ha' := FamilyKey.rows_member m n ha
  have hz := top0 m n h.size
  have ht : turn (u • (1:ℂ)) (spoke a) (-spoke 0) = 0 := by
    simp only [turn,det,spoke,sub_re,sub_im,neg_re,neg_im,smul_re,smul_im,one_re,one_im,
      smul_eq_mul]
    linarith
  have hw := (h.map.orient.zero hm ha' (neg_doubled hz)).mp ht
  rw [h.opposite hz rfl] at hw
  simp only [turn,det,sub_re,sub_im,neg_re,neg_im,h.middle_im hm (by simp),
    hh a ha,h.up ha' rfl] at hw
  unfold shift
  rcases h.height with hb|hb <;> rw [hb] at hw <;> nlinarith [congrArg (d * ·) he]

theorem shift_step (hk : Keeps (rowModel r m n) f) (hh : UnitRow r f d)
    (hu : Middle (halves m n) u) (hv : Middle (halves m n) v) (he : v=u+1) :
    shift f v = shift f u + d := by
  have hm := admits r m n hu
  have hn := admits r m n hv
  have ha := top1 m n h.size
  have hz := top0 m n h.size
  have ht : det (spoke 0-u • (1:ℂ)) (spoke 1-v • (1:ℂ)) = 0 := by
    simp [det,spoke,he]
  have hw := (hk _ hm _ hz _ hn _ ha).mp ht
  have he' := hh 1 h.size
  rw [Nat.cast_one,mul_one] at he'
  simp only [det,sub_re,sub_im,h.middle_im hm (by simp),h.middle_im hn (by simp),
    he',h.up ha rfl] at hw
  unfold shift
  rcases h.height with hb|hb <;> rw [hb] at hw <;> linarith

theorem hit (hd : d=1 ∨ d= -1) (hu : u ∈ halves m n) (he : shift f u=d*u) :
    u ∈ halves i j := by
  have hm := arm_mem (row r) hu
  have hx : f (u • (1:ℂ)) = (d*u) • (1:ℂ) := by
    apply Complex.ext
    · simpa [shift] using he
    simp only [h.middle_im hm (by simp),smul_im,one_im,smul_eq_mul,mul_zero]
  have hn : 0 < u := Pos.halves m n _ hu
  have ht : |d*u|=u := by rcases hd with h'|h' <;> simp [h',abs_of_pos hn]
  have hv : d*u ≠ 0 := abs_pos.mp (ht.symm ▸ hn)
  have hy := ((FamilyKey.axis_of_rows r i j).test _ hv).mp (by rw [←hx];exact h.map.orient.maps hm)
  rwa [ht] at hy

theorem head_subset : head r (halves m n) ⊆ head r (halves i j) := by
  obtain ⟨d,hd,hh⟩ := h.affine_top
  intro u hu
  obtain ⟨hu,hl⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨h.hit hd hu ?_,hl⟩
  have he : ∃ a : ℕ, 2*u=a := by
    rcases mem_union.mp hu with hu|hu
    · obtain ⟨a,_,rfl⟩ := mem_image.mp hu
      exact ⟨2*a+2,by push_cast;ring⟩
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    exact ⟨2*a+1,by push_cast;ring⟩
  obtain ⟨a,he⟩ := he
  rw [he,Nat.cast_lt] at hl
  exact h.shift_head hh hl (Or.inr (Or.inl hu)) he

theorem chain (hk : Keeps (rowModel r m n) f) (hh : UnitRow r f d)
    (hu : shift f u = d*u) (a : ℕ)
    (ha : ∀ b : ℕ, b≤a → Middle (halves m n) (b+u)) :
    shift f (a+u) = d*(a+u) := by
  induction a with
  | zero => simpa using hu
  | succ a ih =>
    have ht := ih (fun b hb => ha b (by omega))
    rw [h.shift_step hk hh (ha a (by omega)) (ha _ le_rfl) (by push_cast; ring),ht]
    push_cast
    ring

theorem halves_subset (hk : Keeps (rowModel r m n) f) : halves m n ⊆ halves i j := by
  obtain ⟨d,hd,hh⟩ := h.affine_top
  intro u hu
  apply h.hit hd hu
  rcases mem_union.mp hu with hu|hu
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    have ha' := mem_range.mp ha
    have hz : shift f 0=d*0 := by rw [h.shift_zero,mul_zero]
    have ht (b : ℕ) (hb : b ≤ a+1) : Middle (halves m n) (b+0) := by
      cases b with
      | zero => exact Or.inl (by simp)
      | succ b =>
        exact Or.inr (Or.inl (mem_union_left _ (mem_image.mpr
          ⟨b,mem_range.mpr (by omega),by simp⟩)))
    simpa using h.chain hk hh hz (a+1) ht
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  have ha' := mem_range.mp ha
  have ht (b : ℕ) (hb : b≤a) : Middle (halves m n) (b+1/2) :=
    Or.inr (Or.inl (mem_union_right _ (mem_image.mpr
      ⟨b,mem_range.mpr (by omega),rfl⟩)))
  have hp : Middle (halves m n) (1/2) := by simpa using ht 0 (Nat.zero_le _)
  have hs := h.shift_head hh (show 1<r from h.size) hp (by norm_num)
  exact h.chain hk hh hs a ht

theorem full (hk : Keeps (rowModel r m n) f) : m=i ∧ n=j := by
  apply FamilyKey.halves_injective
  apply eq_of_subset_of_card_le (h.halves_subset hk)
  rw [halves_card,halves_card,(dimension h.map h.size h.flat).2]

end Frame

end Rows

end OrderTypes

end Directions.Critical
