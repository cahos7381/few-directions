/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedBudget
/-!
# All exceptions in the last half of the preperiod
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

/-- The last two nonperiodic candidates come from external poles or
a centred polygon at the four-saving boundary. -/
def LateSaving (n s t : ℕ) : Prop :=
  RegularSaving n s t ∨ (s=4 ∧ (t=n-1 ∨ (5∣n ∧ t=n))) ∨
    (s=6 ∧ Even n ∧ t=n-2)

def Late (K : IntermediateField ℚ ℝ) (n s : ℕ) : Prop :=
  Possible K n s ∨ (s=4 ∧ (Admissible K (n-1) ∨ (5∣n ∧ Admissible K n))) ∨
    (s=6 ∧ Even n ∧ Admissible K (n-2))

def LateBudget (d n s : ℕ) : Prop :=
  Affordable d n s ∨ (s=4 ∧ (Eligible d (n-1) ∨ (5∣n ∧ Eligible d n))) ∨
    (s=6 ∧ Even n ∧ Eligible d (n-2))

theorem RegularSaving.order (hn : 3≤n) (ht : 4≤t) (hm : m+s=2*n)
    (h : RegularSaving n s t) : OrderAll n m t := by
  revert h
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
    have := Nat.le_mul_of_pos_left t hk
    rw [Nat.sub_mul,one_mul,mul_assoc] at he
    exact .inr (.inr ⟨by omega,.inl ⟨ht,.inl ⟨k,hk,hb,by omega⟩⟩⟩)
  exact .inr (.inl ⟨hm,.inr (.inl (.inr h))⟩)

theorem OrderAll.late (h : OrderAll n m t) (htn : t+2<2*n)
    (hs : 3≤s) (hm : m+s=2*n) : LateSaving n s t := by
  rcases h with ⟨_,_,rfl⟩|⟨_,⟨he,rfl⟩|ho|hp⟩|⟨_,ht'⟩
  · exact .inl (.inl ⟨by omega,rfl⟩)
  · exact .inl (.inr (.inl ⟨by omega,even_iff_two_dvd.mp he,rfl⟩))
  · have h : s=4 := by omega
    subst s
    rcases ho with h|h
    · exact .inl (.inr (.inr (.inl ⟨le_rfl,h⟩)))
    exact .inl (.inr (.inr (.inr ⟨rfl,h⟩)))
  · exact .inr (.inl ⟨by omega,hp⟩)
  rcases ht' with ⟨ht,⟨k,hk,hl,he⟩|⟨j,u,⟨_,_,_,hl,_⟩,rfl⟩⟩|⟨_,he,rfl⟩
  · refine .inl (.inr (.inr (.inl ⟨by omega,(offset_iff (by omega) (by omega)).mpr
      ⟨k,hk,hl,?_⟩⟩)))
    rw [Nat.sub_mul,one_mul,mul_assoc]
    omega
  · omega
  exact .inr (.inr ⟨by omega,he,rfl⟩)

theorem LateSaving.order (hn : 3≤n) (ht : 4≤t) (hm : m+s=2*n)
    (h : LateSaving n s t) : OrderAll n m t := by
  rcases h with h|⟨rfl,ho⟩|⟨rfl,he,h⟩
  · exact h.order hn ht hm
  · exact .inr (.inl ⟨hm,.inr (.inr ho)⟩)
  exact .inr (.inr ⟨by omega,.inr ⟨hm,he,h⟩⟩)

theorem late_of {A : ℕ → Prop} (ht : ∀ t, A t → 4≤t ∧ t+2<2*n)
    (hn : 3≤n) (hs : 3≤s) (hm : m+s=2*n) :
    (∃ t, OrderAll n m t ∧ A t) ↔
      (∃ t, A t ∧ RegularSaving n s t) ∨
      (s=4 ∧ (A (n-1) ∨ (5∣n ∧ A n))) ∨ (s=6 ∧ Even n ∧ A (n-2)) := by
  constructor
  · rintro ⟨t,h,ha⟩
    rcases h.late (ht _ ha).2 hs hm with h|⟨rfl,rfl|⟨hd,rfl⟩⟩|⟨rfl,he,rfl⟩
    · exact .inl ⟨t,ha,h⟩
    · exact .inr (.inl ⟨rfl,.inl ha⟩)
    · exact .inr (.inl ⟨rfl,.inr ⟨hd,ha⟩⟩)
    exact .inr (.inr ⟨rfl,he,ha⟩)
  rintro (⟨t,ha,h⟩|⟨rfl,ha|⟨hd,ha⟩⟩|⟨rfl,he,ha⟩)
  · exact ⟨_,h.order hn (ht _ ha).1 hm,ha⟩
  · exact ⟨_,.inr (.inl ⟨hm,.inr (.inr (.inl rfl))⟩),ha⟩
  · exact ⟨_,.inr (.inl ⟨hm,.inr (.inr (.inr ⟨hd,rfl⟩))⟩),ha⟩
  exact ⟨_,.inr (.inr ⟨by omega,.inr ⟨hm,he,rfl⟩⟩),ha⟩

theorem late_iff [FiniteDimensional ℚ K] (ht : periodBound K+2<2*n)
    (hs : 3≤s) (hm : m+s=2*n) : SpectrumAll K n m ↔ Late K n s := by
  have := (six_admissible K).le_periodBound
  unfold Late
  rw [possible_iff]
  exact late_of (fun _ ha => ⟨ha.1,by have := ha.le_periodBound;omega⟩) (by omega) hs hm

theorem late_budget_iff (ht : cap d+2<2*n) (hn : 3≤n)
    (hs : 3≤s) (hm : m+s=2*n) :
    (∃ t, 4≤t ∧ OrderAll n m t ∧ t.totient≤2*d) ↔ LateBudget d n s := by
  have h := late_of (A:=Eligible d) (fun _ ha => ⟨ha.1,by have := ha.le_cap;omega⟩) hn hs hm
  refine Iff.trans ?_ h
  exact exists_congr fun _ => by unfold Eligible;tauto

theorem Five.late_counts (h : Five) :
    ∃ N : ℕ, ∀ n m s : ℕ, N≤n → 3≤s → m+s=2*n →
      ∀ K : IntermediateField ℚ ℝ, ∀ [FiniteDimensional ℚ K], periodBound K+2<2*n →
      (FrameCount K n m ↔ Late K n s) ∧ (FieldCount K n m ↔ Late K n s) := by
  obtain ⟨N,hN⟩ := h.all
  refine ⟨N,?_⟩
  intro n m s hn hs hm K hK ht
  exact ⟨(hN n m hn K).1.trans (late_iff ht hs hm),
    (hN n m hn K).2.trans (late_iff ht hs hm)⟩

theorem Five.late_degrees (h : Five) :
    ∃ N : ℕ, ∀ n m s : ℕ, N≤n → 3≤s → m+s=2*n →
      ∀ d, cap d+2<2*n →
      (HasCount FrameCount n m d ↔ LateBudget d n s) ∧
      (HasCount FieldCount n m d ↔ LateBudget d n s) := by
  obtain ⟨N,hN⟩ := h.all_degrees
  refine ⟨max N 3,?_⟩
  intro n m s hn hs hm d ht
  have hl := late_budget_iff ht (by omega) hs hm
  exact ⟨(hN n m (by omega) d).1.trans hl,(hN n m (by omega) d).2.trans hl⟩

end Directions.BandGap.Lift.Drop
