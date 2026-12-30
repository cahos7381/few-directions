/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedCap
/-!
# A periodic formula with a degree budget
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

def Affordable (d n s : ℕ) : Prop :=
  ∃ t, Eligible d t ∧ RegularSaving n s t

theorem Affordable.le_cap (h : Affordable d n s) : s≤cap d := by
  obtain ⟨t,ha,h⟩ := h
  have ht := ha.1
  have hb := ha.le_cap
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨_,hl,_⟩|⟨rfl,_⟩ <;> omega

theorem affordable_add (he : 2∣r) (ht : ∀ t, Eligible d t → t∣r) :
    Affordable d (n+r) s ↔ Affordable d n s :=
  exists_congr fun t => and_congr_right fun h => regular_add he (ht t h)

theorem affordable_iff (hn : cap d+2<n) (hs : 3≤s) (hm : m+s=2*n) :
    (∃ t, 4≤t ∧ OrderAll n m t ∧ t.totient ≤ 2*d) ↔ Affordable d n s := by
  constructor
  · rintro ⟨t,ht,h,hu⟩
    have ha : Eligible d t := ⟨ht,hu⟩
    have := ha.le_cap
    exact ⟨t,ha,(regular_iff (by omega) ht (by omega) hs hm).mp h⟩
  rintro ⟨t,ha,h⟩
  have := ha.le_cap
  exact ⟨t,ha.1,(regular_iff (by omega) ha.1 (by omega) hs hm).mpr h,ha.2⟩

theorem Five.bounded_counts (h : Five) :
    ∃ N : ℕ, ∀ n m s : ℕ, N≤n → 3≤s → m+s=2*n →
      ∀ d, cap d+2<n →
      (HasCount FrameCount n m d ↔ Affordable d n s) ∧
      (HasCount FieldCount n m d ↔ Affordable d n s) := by
  obtain ⟨N,hN⟩ := h.all_degrees
  refine ⟨N,?_⟩
  intro n m s hn hs hm d hb
  exact ⟨(hN n m hn d).1.trans (affordable_iff hb hs hm),
    (hN n m hn d).2.trans (affordable_iff hb hs hm)⟩

def budgetSaving (d n : ℕ) : ℕ :=
  ((range (cap d+1)).filter (Affordable d n)).sup id

theorem Affordable.le_saving (h : Affordable d n s) : s ≤ budgetSaving d n :=
  le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.le_cap),h⟩)

theorem three_affordable (n : ℕ) (hd : 0<d) : Affordable d n 3 :=
  ⟨6,six_eligible hd,.inl ⟨rfl,rfl⟩⟩

theorem saving_affordable (n : ℕ) (hd : 0<d) : Affordable d n (budgetSaving d n) := by
  have hn : ((range (cap d+1)).filter (Affordable d n)).Nonempty :=
    ⟨3,mem_filter.mpr ⟨mem_range.mpr (by have := six_le_cap hd;omega),three_affordable n hd⟩⟩
  obtain ⟨t,ht,he⟩ := Finset.sup_mem_of_nonempty (f:=id) hn
  unfold budgetSaving
  rw [←he]
  exact (mem_filter.mp ht).2

theorem budget_period (he : 2∣r) (ht : ∀ t, Eligible d t → t∣r) :
    budgetSaving d (n+r) = budgetSaving d n := by
  unfold budgetSaving
  rw [show Affordable d (n+r) = Affordable d n by
    exact funext fun _ => propext (affordable_add he ht)]

theorem budget_factorial (n : ℕ) (hd : 0<d) :
    budgetSaving d (n+(cap d).factorial) = budgetSaving d n :=
  budget_period (Nat.dvd_factorial (by decide) (by have := six_le_cap hd;omega))
    (fun _ h => Nat.dvd_factorial (by have := h.1;omega) h.le_cap)

theorem budget_iff_dvd (n : ℕ) (hd : 0<d) :
    budgetSaving d n = cap d ↔ cap d∣n := by
  have hb := six_le_cap hd
  constructor
  · intro he
    have hs := saving_affordable n hd
    rw [he] at hs
    obtain ⟨t,ht,h⟩ := hs
    rcases h with ⟨_,_⟩|⟨_,_⟩|⟨_,hl,hdiv⟩|⟨_,_⟩
    · omega
    · omega
    · rw [le_antisymm ht.le_cap hl,Nat.add_sub_cancel] at hdiv
      exact (mul_dvd_mul_iff_left (by decide : (2:ℕ)≠0)).mp hdiv
    omega
  intro hdiv
  apply le_antisymm (saving_affordable n hd).le_cap
  exact Affordable.le_saving ⟨_,cap_eligible hd,.inr (.inr (.inl
    ⟨by omega,le_rfl,by rw [Nat.add_sub_cancel];exact mul_dvd_mul_left _ hdiv⟩))⟩

theorem Five.bounded_minimum (h : Five) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → ∀ d, 0<d → cap d+2<n →
      IsLeast {m | HasCount FieldCount n m d} (2*n-budgetSaving d n) ∧
      IsLeast {m | HasCount FrameCount n m d} (2*n-budgetSaving d n) := by
  obtain ⟨N,hN⟩ := h.bounded_counts
  refine ⟨N,?_⟩
  intro n hn d hd hb
  have h₃ := (three_affordable n hd).le_saving
  have hu := saving_affordable n hd
  have he : 2*n-budgetSaving d n + budgetSaving d n = 2*n := by have := hu.le_cap;omega
  have hf := (hN n _ _ hn h₃ he d hb).2.mpr hu
  have hmin : IsLeast {m | HasCount FrameCount n m d} (2*n-budgetSaving d n) := by
    refine ⟨hf.frame,?_⟩
    intro m hm
    by_cases h : m+3≤2*n
    · have := ((hN n m (2*n-m) hn (by omega) (by omega) d hb).1.mp hm).le_saving
      omega
    omega
  exact ⟨⟨hf,fun _ hm => hmin.2 (HasCount.frame hm)⟩,hmin⟩

end Directions.BandGap.Lift.Drop

