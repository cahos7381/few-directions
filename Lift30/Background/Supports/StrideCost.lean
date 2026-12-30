module

public import Lift30.Background.Supports.StrideProjection

/-!
# Arithmetic constraints for the low part of the prescribed run spectrum
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Run

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}

def FitsLow (n m t N : ℕ) :=
  ∃ h k, 0<h ∧ t≤k ∧ h∣N ∧
    ((m=(2*k-1)*h ∧ 2*n≤m+h) ∨
      (m+4=2*n ∧ m+2=(2*k-1)*h ∧ Even h ∧
        (h=2 ∨ ∃ d, 1<d ∧ Odd d ∧ d∣h)))

variable {U H X : Finset ℂˣ}

theorem period_balance (o : Completion U H X) :
    (U*U).card=(2*(phases H.card U).card-1)*H.card := by
  rw [Nat.sub_mul,one_mul,mul_assoc,←o.size]
  have := o.balance
  omega

theorem low_needed (ht : 2≤t) (hm : m+4≤2*n) (hN : m+2<N)
    (hg : IsPrimitiveRoot g N) (h : Has g N n m t) : FitsLow n m t N := by
  obtain ⟨S,hs,ha,hn,hl⟩ := h
  have hp : 0<N := by omega
  have hu : UnitSet S := fun _ hx => roots_unit hp (hs hx)
  obtain ⟨U,rfl⟩ := exists_lift hu
  have h₁ : (1:ℂˣ)∈U := mem_coords.mp (ha (mem_arc.mpr ⟨0,by omega,pow_zero _⟩))
  rw [card_coords] at hn
  rw [card_lines,card_codes_units hu] at hl
  let H := (U*U).mulStabilizer
  let k := (phases H.card U).card
  rcases (missing U).eq_empty_or_nonempty with he|he
  · have hx : U*U=restricted U :=
      Subset.antisymm (sdiff_eq_empty_iff_subset.mp he) (restricted_subset _)
    have ho : Completion U H (U*H) := ⟨⟨1,h₁⟩,rfl,rfl,by rw [hx];omega⟩
    have hd := root_divisor hs h₁ hp ho
    refine ⟨H.card,k,ho.positive,visit hg ha hd (by rw [hx];omega) ho,hd,
      .inl ⟨?_,?_⟩⟩
    · rw [←hl,←hx];exact period_balance ho
    have hv := ho.balance
    have := card_le_card ho.contain
    rw [hx] at hv
    omega
  have hv := (CompleteViews.Rates.circle_missing hu he).1
  have ho : Shell U H (U*H) := (show EdgeCase U from ⟨hu,by omega,he⟩).shell
  have hd := root_divisor hs h₁ hp ho.toCompletion
  have hb := ho.size_full
  refine ⟨H.card,k,ho.positive,visit hg ha hd (by omega) ho.toCompletion,hd,
    .inr ⟨by omega,?_,ho.even,?_⟩⟩
  · exact (show m+2=(U*U).card by omega).trans ho.factor
  rcases (show 2≤H.card by have := ho.gap_exact;omega).eq_or_lt with h|h
  · exact .inl h.symm
  exact .inr (ho.odd_factor h)

end Turn.Run

end Directions
