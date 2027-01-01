/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fill.CGFillBlock
public import Profile31.Algebraic.CGAlgLoss

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Distinct power levels for arbitrary nonzero multipliers, allowing finite order. -/

namespace ComplexGap

namespace AnyFill

open Fill

variable {q : ℂ} {n H : ℕ}

def levels (q : ℂ) (n : ℕ) := (range n).image (fun i => (q^i)⁻¹)

def volume (q : ℂ) (n H : ℕ) := (levels q n).card * (digits H q n).card

theorem start (q : ℂ) (hn : 1≤n) : 1∈levels q n :=
  mem_image.mpr ⟨0,mem_range.mpr hn,by simp⟩

theorem volume_lower (q : ℂ) (hn : 1≤n) (hH : 2≤H) : H ≤ volume q n H := by
  have hs : (range H).image Nat.cast ⊆ digits H q n := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    cases n with
    | zero => omega
    | succ n => exact digit_mem.mpr ⟨i,mem_range.mp hi,0,digit_zero hH q n,by simp⟩
  have hh := card_le_card hs
  rw [card_image_of_injective _ Nat.cast_injective,card_range] at hh
  exact hh.trans (Nat.le_mul_of_pos_left _ (card_pos.mpr ⟨_,start q hn⟩))

theorem volume_upper (q : ℂ) (n H : ℕ) : volume q n H ≤ n * (digits H q n).card :=
  Nat.mul_le_mul_right _ (card_image_le.trans (card_range n).le)

/-- The shared block interface is used for translations. Dilation has its own scale. -/
def shell (hq : q≠0) (hn : 1≤n) (hH : 2≤H) : Algebraic.Block {(1,1)} H := by
  refine ⟨levels q n,digits H q n,1,one_ne_zero,start _ hn,digit_zero hH _ _,?_,?_,?_⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact inv_ne_zero (pow_ne_zero _ hq)
  · intro z hz
    obtain rfl := mem_singleton.mp hz
    simp
  intro z hz v hv
  obtain rfl := mem_singleton.mp hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  simpa using Tower.fibre_card q H (mem_range.mp hj)

theorem shell_copy (hq : q≠0) (hn : 1≤n) (hH : 2≤H) (t : ℂ) :
    (shell hq hn hH).copy t = block q (digits H q n) n t := by
  change ((levels q n) ×ˢ (digits H q n)).image (fun p => p.1*(t+p.2)/1) = _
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

theorem translation (B : Algebraic.Block {(1,1)} H) (t : ℂ) :
    H * edge (·+1) (B.copy t) ≤ B.size := by
  let F (u : ℂ) := B.B.image (fun x => act (1,1) (B.draw t u x))
  have he : (B.copy t).image (·+1) = B.U.biUnion F := by
    ext x
    constructor
    · intro hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨⟨u,y⟩,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨hu,hy⟩ := mem_product.mp hp
      exact mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨y,hy,by simp [act]⟩⟩
    intro hx
    obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨B.draw t u y,B.mem hu hy,by simp [act]⟩
  rw [edge,he]
  exact Easy.excess_union _ F _ (fun u hu => B.loss_good t (mem_singleton_self _) (by simpa))

theorem many (hq : q≠0) (hn : 1≤n) (hH : 2≤H) (j : ℕ) :
    ∃ B : Finset ℂ, B.card = j * volume q n H ∧
      H * edge (·+1) B ≤ B.card ∧ n * edge (q*·) B ≤ B.card := by
  let X := shell hq hn hH
  induction j with
  | zero => exact ⟨∅,by simp [edge]⟩
  | succ j ih =>
    obtain ⟨B,hb,ht,hd⟩ := ih
    obtain ⟨t,hs,he⟩ := X.fresh B
    refine ⟨X.copy t ∪ B,?_,?_,?_⟩
    · rw [card_union_of_disjoint hs,hb,he,Nat.succ_mul,add_comm]
      rfl
    · rw [card_union_of_disjoint hs]
      apply le_trans (Nat.mul_le_mul_left H (edge_union _ _ _))
      rw [Nat.mul_add,he]
      exact Nat.add_le_add (translation X t) ht
    rw [card_union_of_disjoint hs]
    apply le_trans (Nat.mul_le_mul_left n (edge_union _ _ _))
    rw [Nat.mul_add]
    exact Nat.add_le_add (by unfold X;rw [shell_copy];exact dilation hq t _ _) hd

end AnyFill

end ComplexGap

end Directions.Critical
