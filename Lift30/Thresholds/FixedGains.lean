/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Background.Orders.Corona28Fold
public import Lift30.Background.Orders.Corona28Period
public import Lift30.Background.Results.JamisonLayerBudget
public import Lift30.Thresholds.DropAllMinimum
public import Directions.Arithmetic.Arithmetic28Fields

/-!
# All attainable positive savings over a fixed number field
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

/-- Periodic alternatives for a saving of at least three. -/
def RegularSaving (n s t : ℕ) : Prop :=
  (s=3 ∧ t=6) ∨ (s=4 ∧ 2∣n ∧ t=6) ∨
  (4≤s ∧ Offset n t s) ∨ (s=4 ∧ TwinOrder t ∧ Offset n t 2)

theorem regular_iff (hn : 3≤n) (ht : 4≤t) (htn : t+2<n)
    (hs : 3≤s) (hm : m+s=2*n) :
    OrderAll n m t ↔ RegularSaving n s t := by
  constructor
  · rintro (⟨_,_,rfl⟩|⟨_,⟨he,rfl⟩|ho|rfl|⟨_,rfl⟩⟩|⟨_,ht'⟩)
    · exact .inl ⟨by omega,rfl⟩
    · exact .inr (.inl ⟨by omega,even_iff_two_dvd.mp he,rfl⟩)
    · have h : s=4 := by omega
      subst s
      rcases ho with h|h
      · exact .inr (.inr (.inl ⟨le_rfl,h⟩))
      exact .inr (.inr (.inr ⟨rfl,h⟩))
    · omega
    · omega
    rcases ht' with ⟨_,⟨k,hk,hl,he⟩|⟨j,u,⟨_,_,_,hl,_⟩,rfl⟩⟩|⟨_,_,rfl⟩
    · refine .inr (.inr (.inl ⟨by omega,(offset_iff (by omega) (by omega)).mpr
        ⟨k,hk,hl,?_⟩⟩))
      rw [Nat.sub_mul,one_mul,mul_assoc]
      omega
    · omega
    omega
  rintro (⟨rfl,rfl⟩|⟨rfl,he,rfl⟩|⟨hl,ho⟩|⟨rfl,h⟩)
  · refine .inl ⟨hm.ge,?_,rfl⟩
    rw [Nat.choose_two_right]
    have hx : n*(n-1) = n*n-n := by rw [Nat.mul_sub,mul_one]
    have hy : (5:ℤ)*n ≤ (n:ℤ)*n+6 := by nlinarith [show (3:ℤ)≤n by omega]
    omega
  · exact .inr (.inl ⟨hm,.inl ⟨even_iff_two_dvd.mpr he,rfl⟩⟩)
  · by_cases h : s=4
    · subst s
      exact .inr (.inl ⟨hm,.inr (.inl (.inl ho))⟩)
    obtain ⟨k,hk,hb,he⟩ := (offset_iff (by omega) (by omega)).mp ho
    rw [Nat.sub_mul,one_mul,mul_assoc] at he
    exact .inr (.inr ⟨by omega,.inl ⟨ht,.inl ⟨k,hk,hb,by omega⟩⟩⟩)
  exact .inr (.inl ⟨hm,.inr (.inl (.inr h))⟩)

theorem regular_add (he : 2∣r) (ht : t∣r) :
    RegularSaving (n+r) s t ↔ RegularSaving n s t := by
  unfold RegularSaving
  rw [offset_add ht,offset_add ht,←Nat.dvd_add_iff_left he]

theorem possible_iff : Possible K n s ↔ ∃ t, Admissible K t ∧ RegularSaving n s t := by
  constructor
  · rintro (rfl|⟨rfl,he⟩|⟨t,ht,h⟩)
    · exact ⟨6,six_admissible K,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨6,six_admissible K,.inr (.inl ⟨rfl,he,rfl⟩)⟩
    exact ⟨t,ht,.inr (.inr h)⟩
  rintro ⟨t,ht,⟨rfl,_⟩|⟨rfl,he,_⟩|h⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨rfl,he⟩)
  exact .inr (.inr ⟨t,ht,h⟩)

theorem possible_add (he : 2∣r) (ht : ∀ t, Admissible K t → t∣r) :
    Possible K (n+r) s ↔ Possible K n s := by
  rw [possible_iff,possible_iff]
  exact exists_congr fun t => and_congr_right fun h => regular_add he (ht t h)

variable [FiniteDimensional ℚ K]

theorem fixed_iff (hn : periodBound K+2<n) (hs : 3≤s) (hm : m+s=2*n) :
    SpectrumAll K n m ↔ Possible K n s := by
  rw [possible_iff]
  constructor
  · rintro ⟨t,h,ha⟩
    have := ha.le_periodBound
    exact ⟨t,ha,(regular_iff (by omega) ha.1 (by omega) hs hm).mp h⟩
  rintro ⟨t,ha,h⟩
  have := ha.le_periodBound
  exact ⟨t,(regular_iff (by omega) ha.1 (by omega) hs hm).mpr h,ha⟩

theorem Five.fixed_counts (h : Five) :
    ∃ N : ℕ, ∀ n m s : ℕ, N≤n → 3≤s → m+s=2*n →
      ∀ K : IntermediateField ℚ ℝ, ∀ [FiniteDimensional ℚ K], periodBound K+2<n →
      (FrameCount K n m ↔ Possible K n s) ∧ (FieldCount K n m ↔ Possible K n s) := by
  obtain ⟨N,hN⟩ := h.all
  refine ⟨N,?_⟩
  intro n m s hn hs hm K hK hb
  exact ⟨(hN n m hn K).1.trans (fixed_iff hb hs hm),
    (hN n m hn K).2.trans (fixed_iff hb hs hm)⟩

theorem first_fixed (hn : periodBound K+2<n) : firstCount K n = fieldMinimum K n := by
  have h₃ := best_three K n
  have hu := best_le_periodBound K n
  have hf : fieldMinimum K n + best K n = 2*n := by unfold fieldMinimum;omega
  have hmin : IsLeast {m | SpectrumAll K n m} (fieldMinimum K n) := by
    refine ⟨(fixed_iff hn h₃ hf).mpr (best_possible K n),?_⟩
    intro m hm
    by_cases h : m+3≤2*n
    · have := ((fixed_iff hn (show 3≤2*n-m by omega) (by omega : m+(2*n-m)=2*n)).mp hm).le_best
      omega
    omega
  exact hmin.csInf_eq

theorem Five.fixed_minimum (h : Five) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n →
      ∀ K : IntermediateField ℚ ℝ, ∀ [FiniteDimensional ℚ K], periodBound K+2<n →
      IsLeast {m | FieldCount K n m} (fieldMinimum K n) ∧
      IsLeast {m | FrameCount K n m} (fieldMinimum K n) := by
  obtain ⟨N,hN⟩ := h.field_minimum
  refine ⟨N,?_⟩
  intro n hn K hK hb
  rw [←first_fixed hb]
  exact hN n hn K

end Directions.BandGap.Lift.Drop
