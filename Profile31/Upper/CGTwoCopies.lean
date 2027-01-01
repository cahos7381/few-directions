/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Upper.CGTwoLayer

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Separating the power layers and repeating complete blocks. -/

namespace ComplexGap

namespace Two

open Fill

variable {S : Finset Chart} {q : ℂ} {n H d : ℕ} {v : Fin d → ℂ} {z : Chart}

def Safe (S : Finset Chart) (q : ℂ) (n H : ℕ) (B : Finset ℂ) : Prop :=
  n * edge (q*·) B ≤ B.card ∧ ∀ z∈S, H * edge (act (shift z)) B ≤ 2*B.card

theorem Safe.union {A B : Finset ℂ} (ha : Safe S q n H A) (hb : Safe S q n H B)
    (hd : Disjoint A B) : Safe S q n H (A∪B) := by
  constructor
  · rw [card_union_of_disjoint hd]
    apply le_trans (Nat.mul_le_mul_left n (edge_union _ _ _))
    rw [mul_add]
    exact Nat.add_le_add ha.1 hb.1
  intro z hz
  rw [card_union_of_disjoint hd,mul_add]
  apply le_trans (Nat.mul_le_mul_left H (edge_union _ _ _))
  rw [mul_add]
  exact Nat.add_le_add (ha.2 z hz) (hb.2 z hz)

namespace Data

variable (D : Data S q v)

def volume (n H : ℕ) := (AnyFill.levels q n).card*(D.seed n H).card

theorem volume_pos (hn : 1≤n) (hH : 1≤H) : 0 < D.volume n H :=
  Nat.mul_pos (card_pos.mpr ⟨_,AnyFill.start q hn⟩) (card_pos.mpr ⟨_,D.seed_zero n hH⟩)

theorem volume_bound (n H : ℕ) : D.volume n H ≤ n * D.cap n H :=
  Nat.mul_le_mul (card_image_le.trans (card_range n).le) (D.card_seed _ _)

theorem shell_copy (hq : q≠0) (hs : Left S q) (hn : 1≤n) (hH : 1≤H) (t : ℂ) :
    (D.shell hq hs hn hH).copy t = block q (D.seed n H) n t := by
  change ((AnyFill.levels q n) ×ˢ (D.seed n H)).image (fun p => p.1*(t+p.2)/1) = _
  ext x
  rw [mem_image,mem_block]
  constructor
  · rintro ⟨⟨u,y⟩,hp,rfl⟩
    obtain ⟨hu,hy⟩ := mem_product.mp hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    exact ⟨j,mem_range.mp hj,y,hy,by simp [div_eq_mul_inv,add_comm,mul_comm]⟩
  rintro ⟨j,hj,y,hy,rfl⟩
  exact ⟨((q^j)⁻¹,y),mem_product.mpr ⟨mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩,hy⟩,
    by simp [div_eq_mul_inv,add_comm,mul_comm]⟩

theorem many (hq : q≠0) (hs : Left S q) (hn : 1≤n) (hH : 1≤H) (j : ℕ) :
    ∃ B : Finset ℂ, B.card=j*D.volume n H ∧ Safe S q n H B := by
  let X := D.shell hq hs hn hH
  induction j with
  | zero => exact ⟨∅,by simp [Safe,edge]⟩
  | succ j ih =>
    obtain ⟨B,hb,hB⟩ := ih
    obtain ⟨t,hd,he⟩ := X.fresh B
    have hX : Safe S q n H (X.copy t) := by
      constructor
      · unfold X
        rw [D.shell_copy]
        exact dilation hq t _ _
      intro z hz
      rw [he]
      exact X.loss_sum t (mem_image_of_mem _ hz) one_ne_zero
    refine ⟨X.copy t∪B,?_,hX.union hB hd⟩
    rw [card_union_of_disjoint hd,hb,he,Nat.succ_mul,add_comm]
    rfl

end Data

end Two

end ComplexGap

end Directions.Critical
