/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Real.CGRealProject
public import Profile31.Fibres.FibreMin

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.RealModel

/-! Equality of the attainable costs and hence of the minima, for
every fixed size and with either choice of the marked unit interval. -/

variable {T : Finset Point}

def eligible (mark : Bool) (k : ℕ) (A : Finset ℝ) : Prop :=
  A.card=k ∧ (mark=true → 0∈A ∧ 1∈A)

def attainable (T : Finset Point) (k : ℕ) (mark : Bool) :=
  {e : ℕ | ∃ A : Finset ℝ, eligible mark k A ∧ excess (A.image Complex.ofReal) T=e}

def leastExcess (T : Finset Point) (k : ℕ) (mark : Bool) :=
  sInf (attainable T k mark)

theorem lift_eligible {A : Finset ℝ} {k : ℕ} {mark : Bool} (ha : eligible mark k A) :
    Fibres.eligible mark k (A.image Complex.ofReal) := by
  refine ⟨(card_image_of_injective _ Complex.ofReal_injective).trans ha.1,?_⟩
  intro h
  obtain ⟨h₀,h₁⟩ := ha.2 h
  exact ⟨mem_image.mpr ⟨0,h₀,by simp⟩,mem_image.mpr ⟨1,h₁,by simp⟩⟩

theorem attainable_eq (hT : RealTemplate T) (k : ℕ) (mark : Bool) :
    attainable T k mark =
      {e : ℕ | ∃ A : Finset ℂ, Fibres.eligible mark k A ∧ excess A T=e} := by
  ext e
  constructor
  · rintro ⟨A,ha,he⟩
    exact ⟨_,lift_eligible ha,he⟩
  rintro ⟨A,ha,he⟩
  obtain ⟨B,hb,h₀,h₁,hd⟩ := project hT A
  exact ⟨B,⟨hb.trans ha.1,fun h => ⟨h₀ (ha.2 h).1,h₁ (ha.2 h).2⟩⟩,hd.trans he⟩

theorem least_eq (hT : RealTemplate T) (k : ℕ) (mark : Bool) :
    leastExcess T k mark=Fibres.leastExcess T k mark :=
  congrArg sInf (attainable_eq hT k mark)

theorem minimum_attained (hT : RealTemplate T) {k : ℕ} (hk : 2≤k) (mark : Bool) :
    ∃ A : Finset ℝ, eligible mark k A ∧
      excess (A.image Complex.ofReal) T=leastExcess T k mark := by
  change leastExcess T k mark∈attainable T k mark
  rw [least_eq hT,attainable_eq hT]
  exact Fibres.minimum_attained T hk mark

theorem minimum_le {A : Finset ℝ} {k : ℕ} {mark : Bool} (ha : eligible mark k A)
    (T : Finset Point) : leastExcess T k mark ≤ excess (A.image Complex.ofReal) T :=
  Nat.sInf_le (s:=attainable T k mark) ⟨A,ha,rfl⟩

end Directions.Critical.ComplexGap.RealModel
