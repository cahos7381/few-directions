module

public import Addenda.Counting.Critical28Unique

/-!
# An exact decomposition into a critical quotient and a critical slice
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

structure Split (A T : Finset ℂ) (h : ℕ) (b : ℂ) : Prop where
  low : Low A h
  small : 2*(slice h A b).card≤h
  alone : Alone (proj h A) b
  outer : Solution (proj h A) (proj h T)
  inner : Solution (slice h A b) (slice h T (b*b))
  rigid : RigidChoice (slice h T (b*b))
  size : A.card=((proj h A).card-1)*h+(slice h A b).card
  recover : A = Phase.lift h ((proj h A).erase b) ∪ slice h A b

theorem Sparse.split (s : Sparse A h b) (ha : Solution A T) (hr : RigidChoice T) :
    Split A T h b := by
  obtain ⟨hu,rfl,hc⟩ := ha
  have h₁ := s.projection_lower hu
  have h₂ := s.slice_lower hu hr
  have h₃ := s.cap hu
  have h₄ := (card_le_card (split_sub s.pos A b)).trans_eq h₃
  have h₅ := s.total hu
  have h₆ := s.many
  have hm := Nat.mul_le_mul_right h (show 2*((proj h A).card-1)≤(proj h (A*A)).card-1 by omega)
  rw [mul_assoc] at hm
  have he : (proj h (A*A)).card-1=2*((proj h A).card-1) :=
    Nat.eq_of_mul_eq_mul_right s.pos (by rw [mul_assoc];omega)
  exact ⟨s.toLow,s.small,s.alone hu,⟨power_unit hu _,(proj_sq h A).symm,by omega⟩,
    ⟨slice_unit hu _ _,(s.inner hu).symm,by omega⟩,s.slice_rigid hu hr,by omega,
    eq_of_subset_of_card_le (split_sub s.pos A b) (by omega)⟩

def Reduced (A : Finset ℂ) : Prop := ∀ q, Low A q → q=1

theorem biggest (hk : 2≤A.card) : ∃ h, Low A h ∧ Reduced (proj h A) := by
  let H := (range A.card).filter (Low A)
  have h₁ : Low A 1 := ⟨by decide,by rwa [one_proj],by rw [one_proj,mul_one];omega⟩
  have he : H.Nonempty := ⟨1,mem_filter.mpr ⟨mem_range.mpr (by omega),h₁⟩⟩
  obtain ⟨h,hh,hh'⟩ := exists_max_image H id he
  have f := (mem_filter.mp hh).2
  refine ⟨h,f,fun q g => ?_⟩
  have hm : Low A (h*q) := by
    refine ⟨Nat.mul_pos f.pos g.pos,by rw [proj_comp];exact g.many,?_⟩
    have hl := Nat.mul_le_mul_right h (Nat.succ_le_of_lt g.cost)
    rw [proj_comp,mul_comm h q,←mul_assoc]
    rw [Nat.succ_mul,add_mul] at hl
    have := f.cost
    omega
  have hn : h*q<A.card := by
    have := Nat.mul_le_mul_right (h*q) hm.many
    have := hm.cost
    omega
  have hx : h*q≤h := hh' _ (mem_filter.mpr ⟨mem_range.mpr hn,hm⟩)
  have he' : q≤1 := Nat.le_of_mul_le_mul_left (by rwa [mul_one]) f.pos
  exact le_antisymm he' g.pos

theorem first_split (s : Solution A T) (hr : RigidChoice T) (hk : 2≤A.card) :
    Reduced A ∨ ∃ h, 2≤h ∧ Reduced (proj h A) ∧ ∃ b, Split A T h b := by
  obtain ⟨h,hf,hg⟩ := biggest hk
  have hp := hf.pos
  by_cases he : h=1
  · left
    rwa [he,one_proj] at hg
  obtain ⟨b,hb⟩ := hf.sparse s.unit (by rwa [s.labels]) (by omega)
  exact .inr ⟨h,by omega,hg,b,hb.split s hr⟩

end Critical

end Bands
end Directions
