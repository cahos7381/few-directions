/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundaryMoves

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! Between two consecutive diagonal sums lie two distinct cross sums.
Thus a positive non-unit dilate triples cardinality minus one. -/

variable {A B : Finset ℝ} {q b : ℝ} {r s : ℕ}

def grow (q : ℝ) (B : Finset ℝ) : Finset ℝ :=
  image₂ (fun x y => x+q*y) B B

theorem triple (hq : 0<q) (hn : q≠1) (B : Finset ℝ) :
    3*(B.card-1) ≤ (grow q B).card-1 := by
  induction B using Finset.induction_on_max with
  | empty => simp
  | @insert a B h ih =>
    have ha : a ∉ B := fun hm => (h _ hm).false
    rw [card_insert_of_notMem ha]
    by_cases he : B.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp he]
    obtain ⟨u,hu,hm⟩ := B.exists_max_image id he
    have hl := h u hu
    have hv (z : ℝ) (hz : z∈grow q B) : z≤u+q*u := by
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_image₂.mp hz
      exact add_le_add (hm x hx) (mul_le_mul_of_nonneg_left (hm y hy) hq.le)
    have h₁ : u+q*u < a+q*u := by linarith
    have h₂ : u+q*u < u+q*a := by nlinarith
    have h₃ : a+q*u < a+q*a := by nlinarith
    have h₄ : u+q*a < a+q*a := by linarith
    have h₅ : a+q*u ≠ u+q*a := by
      intro hh
      have hf : (q-1)*(a-u) = 0 := by linarith
      exact (mul_ne_zero (sub_ne_zero.mpr hn) (sub_ne_zero.mpr hl.ne')) hf
    have hs : insert (a+q*a) (insert (u+q*a) (insert (a+q*u) (grow q B))) ⊆
        grow q (insert a B) := by
      intro z hz
      simp only [mem_insert] at hz
      apply mem_image₂.mpr
      rcases hz with rfl|rfl|rfl|hz
      · exact ⟨_,mem_insert_self ..,_,mem_insert_self ..,rfl⟩
      · exact ⟨_,mem_insert_of_mem hu,_,mem_insert_self ..,rfl⟩
      · exact ⟨_,mem_insert_self ..,_,mem_insert_of_mem hu,rfl⟩
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_image₂.mp hz
      exact ⟨_,mem_insert_of_mem hx,_,mem_insert_of_mem hy,rfl⟩
    have h₆ := card_le_card hs
    have out {z : ℝ} (hz : u+q*u < z) : z ∉ grow q B := fun hh => hz.not_ge (hv _ hh)
    rw [card_insert_of_notMem (by simp [h₄.ne',h₃.ne',out (h₁.trans h₃)]),
        card_insert_of_notMem (by simp [Ne.symm h₅,out h₂]),
        card_insert_of_notMem (out h₁)] at h₆
    have hx := card_pos.mpr he
    have hy : 0 < (grow q B).card :=
      card_pos.mpr ⟨u+q*u,mem_image₂.mpr ⟨u,hu,u,hu,rfl⟩⟩
    omega

def cost (j : ℕ) := 10*2^j - 4

theorem cost_step (j : ℕ) : cost (j+1) = 2*cost j + 4 := by
  unfold cost
  rw [pow_succ]
  have := Nat.two_pow_pos j
  omega

theorem expand (hn : q≠0) (hp : q≠1) (hm : q≠-1) (hf : Near A r (fun x => q*x+b))
    (hb : Moves A (6*r) B) (j : ℕ) :
    ∃ W : Finset ℝ, Moves A (cost j*r) W ∧ 3^j*(B.card-1) ≤ W.card-1 := by
  have hq : 0<q*q := mul_self_pos.mpr hn
  have hu : q*q ≠ 1 := by
    intro he
    have hz : (q-1)*(q+1) = 0 := by linarith
    exact (mul_ne_zero (sub_ne_zero.mpr hp) (by exact fun h => hm (by linarith))) hz
  have hg : Near A (r+r) (fun x => (q*q)*x+(q*b+b)) := by
    have he : (fun x => (q*q)*x+(q*b+b)) =
        (fun x => q*x+b) ∘ (fun x => q*x+b) := by
      funext x
      simp only [Function.comp_apply]
      ring
    rw [he]
    exact hf.comp hf
  induction j with
  | zero => exact ⟨B,hb,by simp⟩
  | succ j ih =>
    obtain ⟨W,hW,hw⟩ := ih
    refine ⟨grow (q*q) W,?_,?_⟩
    · intro t ht
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_image₂.mp ht
      exact (combine hg hq.ne' (hW x hx) (hW y hy)).mono (by rw [cost_step];nlinarith)
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left _ hw).trans (triple hq hu W)

end Boundary

end Directions.Critical
