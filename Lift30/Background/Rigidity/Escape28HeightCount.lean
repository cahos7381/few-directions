module

public import Lift30.Background.Rigidity.Escape28Denominator
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order

/-!
# Counting rational velocities with a power separation along the height axis
-/

@[expose] public section
noncomputable section

open Finset

namespace Directions.BandGap.Escape28.Clock

variable {α : Type*} {x : ℚ} {h R C H : ℕ}

theorem positive_size (x : ℚ) : 0 < size x := x.den_pos.trans_le (le_max_left ..)

theorem few_small (T : Finset ℚ) (ht : ∀ x ∈ T, size x ≤ h) :
    T.card ≤ 3*h^2 := by
  let box := Icc (-(h:ℤ)) (h:ℤ) ×ˢ Ico 1 (h+1)
  have he : T.card ≤ box.card := by
    apply card_le_card_of_injOn (fun x => (x.num,x.den))
    · intro x hx
      obtain ⟨hd,hn⟩ := max_le_iff.mp (ht _ hx)
      have := x.den_pos
      simp only [box,mem_coe,mem_product,mem_Icc,mem_Ico]
      omega
    intro x _ y _ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact (Rat.num_div_den x).symm.trans (by rw [h₁,h₂,Rat.num_div_den])
  unfold box at he
  rw [card_product,Int.card_Icc,Nat.card_Ico,show h+1-1=h by omega] at he
  apply he.trans
  rw [show ((h:ℤ)+1- -h).toNat=2*h+1 by omega]
  nlinarith [Nat.le_mul_self h]

theorem packing (S : Finset α) (f : α → ℤ) (hR : ∀ p ∈ S, (f p).natAbs ≤ R)
    (hH : ∀ _p ∈ S, H ≤ C*R)
    (hgap : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → H ≤ C*(f p-f q).natAbs) :
    H*S.card ≤ 3*C*R := by
  let F := fun w : α × ℕ => (C:ℤ)*f w.1 + w.2
  have he : (S ×ˢ range H).card ≤ (Ico (-((C:ℤ)*R)) (2*C*R)).card := by
    apply card_le_card_of_injOn F
    · rintro ⟨p,k⟩ hp
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      have hc := hR p ha
      have hd := hH _ ha
      have hl : -(R:ℤ) ≤ f p := by omega
      have hu : f p ≤ (R:ℤ) := by omega
      have hk : (k:ℤ) < (C:ℤ)*R := by exact_mod_cast (mem_range.mp hb).trans_le hd
      change (C:ℤ)*f p+k ∈ Ico (-((C:ℤ)*R)) (2*C*R)
      rw [mem_Ico]
      constructor <;> nlinarith
    rintro ⟨p,k⟩ hp ⟨q,l⟩ hq he
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨hc,hd⟩ := mem_product.mp hq
    have hk : k < H := mem_range.mp hb
    have hl : l < H := mem_range.mp hd
    change (C:ℤ)*f p+k = (C:ℤ)*f q+l at he
    have hpq : p = q := by
      by_contra hh
      have hv := hgap p ha q hc hh
      have hm : (C:ℤ)*(f p-f q) = (l:ℤ)-k := by linarith
      apply_fun Int.natAbs at hm
      rw [Int.natAbs_mul,Int.natAbs_natCast] at hm
      omega
    subst q
    exact Prod.ext rfl (by dsimp; omega)
  rw [card_product,card_range,Int.card_Ico] at he
  rw [mul_comm H]
  apply he.trans
  exact le_of_eq (by
    rw [show (2*(C:ℤ)*R- -(C*R))=↑(3*C*R:ℕ) by push_cast; ring]
    exact Int.toNat_natCast _)

theorem telescope (f : ℕ → ℕ) (A : ℕ)
    (hf : ∀ h : ℕ, h*(h-1)*f h ≤ A) (Q t : ℕ) :
    Q*∑ h ∈ Ico (Q+1) (Q+1+t), f h ≤ A := by
  induction t generalizing Q with
  | zero => simp
  | succ t ih =>
    rw [show Q+1+(t+1)=Q+1+1+t by omega,
      ← sum_Ico_consecutive f (show Q+1 ≤ Q+1+1 by omega) (show Q+1+1 ≤ Q+1+1+t by omega),
      sum_Ico_succ_top le_rfl,Ico_self,sum_empty,zero_add]
    have he := hf (Q+1)
    rw [Nat.add_sub_cancel] at he
    have hu := Nat.mul_le_mul_left Q (ih (Q+1))
    apply le_of_mul_le_mul_left _ (show 0 < Q+1 by omega)
    linarith

end Directions.BandGap.Escape28.Clock
