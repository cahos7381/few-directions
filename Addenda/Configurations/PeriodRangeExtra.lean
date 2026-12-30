module

public import Addenda.Configurations.PeriodRangeParameter

/-!
# One unconstrained marker preserves the integral period
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PeriodRange

open scoped Classical
open AngleGrid AngleRay AngleSieve AngleFlat Matrix
variable {n m r q d h N J K L : ℕ} {S T : Finset ℕ} {ι κ : Type}
  {a i j k l : ι} {b : κ} {f g y : ι → ℝ} {w : κ → ℝ} {e : ι ≃ κ}
  {c : ℝ} {t : ℤ}

def drop (a : ι) : Option ι → ι := fun j => j.getD a

def flag (ι : Type) : Option ι → ℝ := fun j => if j=none then 1 else 0

def extra (a : ι) (f : ι → ℝ) (x : ℝ) := mix (f ∘ drop a) (flag ι) x

theorem flag_none (ι : Type) : flag ι none=1 := by simp [flag]
theorem flag_some (i : ι) : flag ι (some i)=0 := by simp [flag]

theorem extra_some (i : ι) : extra a f c (some i)=f i := by simp [extra,mix,flag_some,drop]

theorem extra_none (hf : f a=0) (c : ℝ) : extra a f c none=c := by
  simp [extra,mix,flag_none,drop,hf]

theorem extra_normal (hf : AngleGrid.normalized a f) (hc : c∈Set.Ioo (0:ℝ) 1) :
    AngleGrid.normalized (some a) (extra a f c) := by
  refine ⟨by rw [extra_some,hf.1],?_⟩
  rintro (_|i)
  · rw [extra_none hf.1];exact ⟨hc.1.le,hc.2⟩
  rw [extra_some];exact hf.2 i

theorem extra_inj (hi : Function.Injective f) (hh : good (f ∘ drop a) (flag ι) c) :
    Function.Injective (extra a f c) := by
  apply hh.inj
  rintro (_|i) (_|j) he hg <;> simp [flag,drop] at he hg ⊢
  exact hi he

theorem restrict_extra {u : Option ι → ℝ} {x : ℝ}
    (h : obeys (some a) (extra a f c) u x) :
    obeys a f (u ∘ some) x := by
  refine ⟨h.1,fun i j k l t ht he => ?_⟩
  exact h.2 _ _ _ _ _ ht (by simpa only [extra_some] using he)

theorem lift_extra {x : ℝ} (hh : good (f ∘ drop a) (flag ι) c)
    (h : obeys a f g x) : obeys (some a) (extra a f c) (g ∘ drop a) x := by
  refine ⟨h.1,fun i j k l t ht he => ?_⟩
  exact h.2 _ _ _ _ t ht (hh i j k l t ht he).1

theorem extra_period [Fintype ι] (hh : good (f ∘ drop a) (flag ι) c) :
    period (some a) (extra a f c)=period a f := by
  apply Nat.dvd_antisymm
  · obtain ⟨z,hz⟩ := index_tied a f
    exact index_dvd (z:=z ∘ drop a) (integer_ties.mpr (lift_extra hh (integer_ties.mp hz)))
  obtain ⟨z,hz⟩ := index_tied (some a) (extra a f c)
  exact index_dvd (z:=z ∘ some) (integer_ties.mpr (restrict_extra (integer_ties.mp hz)))

end PeriodRange

end Directions
