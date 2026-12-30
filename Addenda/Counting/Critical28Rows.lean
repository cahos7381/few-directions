module

public import Addenda.Counting.Critical28Packets

/-!
# Uniform estimates in the subgroup order with no polynomial loss
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

theorem pack_binary (ht : UnitSet T) (s : Good A T 2 b) (f : Solution A T) :
    (pack T 2 b).card≤2^(A.card/3+2) := by
  have h := s.1
  have hu := h.low.many
  have hh := h.size
  have hp := card_pos.mpr (in_fibre h.alone.1)
  have hv := h.small
  have hq : ((pack T 2 b).image (proj 2)).card ≤ 2^(A.card/3) := by
    rcases s.2 rfl with he|he
    · exact (he.few h.outer hu (fun _ hx => (projected ht f.odd _ hx).1)).trans
        (by simpa only [pow_one] using Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (show 1≤A.card/3 by omega))
    rw [show A.card/3=(2*(proj 2 A).card-1)/3 by omega]
    exact narrow_choices h.outer.width (h.label f.unit) (projected ht f.odd) he
  rw [pow_add]
  exact (pack_count ht h f).trans (Nat.mul_le_mul hq (Nat.pow_le_pow_right
    (by decide) (by omega)))

theorem row_estimate (ht : UnitSet T) (hr : RigidChoice T) (ho : Odd T.card) (hh : 2≤h)
    (hf : ∀ A b, Solution A T → Good A T h b → (pack T h b).card≤2^q) :
    (row T h).card≤2^(q+1) := by
  rcases (row T h).eq_empty_or_nonempty with he|⟨A,hA⟩
  · rw [he,card_empty];exact Nat.zero_le _
  obtain ⟨f,b,s⟩ := (in_row ht ho).mp hA
  have hm : (pack T h (-b)).card≤2^q := by
    rcases (pack T h (-b)).eq_empty_or_nonempty with h|⟨B,hB⟩
    · rw [h,card_empty];exact Nat.zero_le _
    obtain ⟨i,g⟩ := (in_pack ht ho).mp hB
    exact hf _ _ i g
  rw [pow_succ,mul_two]
  exact (card_le_card (row_sub ht hr hh s.1 f)).trans
    ((card_union_le ..).trans (Nat.add_le_add (hf _ _ f s) hm))

def weight (k h : ℕ) : ℕ :=
  2^(k/3+4-h/3) + (if k-k/3≤h then 2^(k-h+3) else 0)

theorem row_weight (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*k=T.card+1)
    (hh : 2≤h) (hl : h<k) : (row T h).card≤weight k h := by
  have ho : Odd T.card := ⟨k-1,by omega⟩
  unfold weight
  by_cases he : h=2
  · subst h
    refine (row_estimate ht hr ho (by decide : 2≤2) (q:=k/3+2) ?_).trans ?_
    · intro A b f h
      have ha : A.card=k := by have := f.width;omega
      rw [←ha]
      exact pack_binary ht h f
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_add_right ..)
  rcases (row T h).eq_empty_or_nonempty with hz|⟨A,hA⟩
  · rw [hz,card_empty];exact Nat.zero_le _
  obtain ⟨f,b,s,-⟩ := (in_row ht ho).mp hA
  have hv : (row T h).card ≤ 2^((proj h A).card-1+(slice h A b).card+1+1) := by
    apply row_estimate ht hr ho hh
    intro B c g t
    rw [s.depth t.1,s.internal f t.1 g]
    exact pack_bound ht t.1 g
  have ha : A.card=k := by have := f.width;omega
  have hs := s.size
  have hs' := s.small
  have ht' := s.low.many
  by_cases hc : (proj h A).card=2
  · rw [hc,show 2-1=1 by decide,one_mul] at hs
    rw [ite_eq_left (by omega)]
    exact hv.trans (le_add_left (Nat.pow_le_pow_right (by decide) (by omega)))
  have hd := Nat.mul_le_mul_right (h-3) (show 2≤(proj h A).card-1 by omega)
  rw [Nat.mul_sub ((proj h A).card-1)] at hd
  have ht₀ := Nat.mul_le_mul_left ((proj h A).card-1) (show 3≤h by omega)
  exact hv.trans (le_add_right (Nat.pow_le_pow_right (by decide) (by omega)))

end Critical

end Bands
end Directions
