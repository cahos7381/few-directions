/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.DyadicReal
public import Toric31.TransferDescent

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Transfer.Dyadic

open Levels RealModel
open scoped Topology

variable {d n s k : ℕ} {V : Finset (ℝ × ℝ)}

/-- The real slope prices obtained with rational abscissae on the baseline. -/
def rationalAttainable (V : Finset (ℝ × ℝ)) (k : ℕ) (b : Bool) : Set ℕ :=
  {e | ∃ A : Finset ℚ, A.card=k ∧ (b=true → 0∈A ∧ 1∈A) ∧
    Cartesian.excess (A.image ((↑) : ℚ → ℝ)) V=e}

def rationalLeast (V : Finset (ℝ × ℝ)) (k : ℕ) (b : Bool) :=
  sInf (rationalAttainable V k b)

theorem rat_price (A : Finset ℚ) (V : Finset (ℝ × ℝ)) :
    Cartesian.excess (A.image ((↑) : ℚ → ℝ)) V =
      excess (A.image ((↑) : ℚ → ℂ)) (liftTemplate V) := by
  rw [Cartesian.excess_eq,image_image]
  simp [Function.comp_def]

theorem Grid.rational (h : Grid V) :
    ∀ p∈liftTemplate V, ∃ x y : ℚ, p=((x:ℂ),(y:ℂ)) := by
  intro p hp
  obtain ⟨hx,b,hb⟩ := grid_iff.mp h p hp
  have hv : p.2=(((2:ℚ)^b:ℚ):ℂ) := by simpa using hb
  rcases hx with hx|⟨a,ha⟩
  · exact ⟨0,_,Prod.ext (by simpa using hx) hv⟩
  exact ⟨2^a,_,Prod.ext (by simpa using ha) hv⟩

theorem of_rational (h : ∀ p∈liftTemplate V, ∃ x y : ℚ, p=((x:ℂ),(y:ℂ)))
    (k : ℕ) (b : Bool) :
    rationalAttainable V k b = attainable (liftTemplate V) k b := by
  ext e
  constructor
  · rintro ⟨A,hA,hb,rfl⟩
    rw [rat_price]
    refine ⟨_,⟨(card_image_of_injective _ Rat.cast_injective).trans hA,?_⟩,rfl⟩
    intro h'
    exact ⟨mem_image.mpr ⟨0,(hb h').1,by simp⟩,mem_image.mpr ⟨1,(hb h').2,by simp⟩⟩
  rintro ⟨A,ha,rfl⟩
  obtain ⟨B,hB⟩ := rational_replay _ h A
  obtain ⟨hc,hm⟩ := hB.eligible_iff.mp ha
  rw [card_image_of_injective _ Rat.cast_injective] at hc
  refine ⟨B,hc,?_,(rat_price _ _).trans hB.price.symm⟩
  intro h'
  obtain ⟨hu,hv⟩ := hm h'
  obtain ⟨u,hu,heu⟩ := mem_image.mp hu
  obtain ⟨v,hv,hev⟩ := mem_image.mp hv
  have hu' : u=0 := by exact_mod_cast heu
  have hv' : v=1 := by exact_mod_cast hev
  exact ⟨hu' ▸ hu,hv' ▸ hv⟩

theorem cartesian_attainable (V : Finset (ℝ × ℝ)) (k : ℕ) (b : Bool) :
    Cartesian.attainable V k b = attainable (liftTemplate V) k b := by
  rw [Cartesian.attainable_eq,RealModel.attainable_eq (real_lift V)]
  rfl

theorem Grid.attainable_eq (h : Grid V) (k : ℕ) (b : Bool) :
    rationalAttainable V k b = Cartesian.attainable V k b :=
  (of_rational h.rational k b).trans (cartesian_attainable V k b).symm

theorem Grid.least_eq (h : Grid V) (k : ℕ) (b : Bool) :
    rationalLeast V k b = Cartesian.leastExcess V k b :=
  congrArg sInf (h.attainable_eq k b)

theorem Grid.minimum (h : Grid V) (hk : 2≤k) (b : Bool) :
    ∃ A : Finset ℚ, A.card=k ∧ (b=true → 0∈A ∧ 1∈A) ∧
      Cartesian.excess (A.image ((↑) : ℚ → ℝ)) V=Cartesian.leastExcess V k b := by
  obtain ⟨A,hA,hm,he⟩ := rational_minimum _ h.rational hk b
  exact ⟨A,hA,hm,(rat_price _ _).trans (he.trans (Cartesian.least_eq V k b).symm)⟩

end Directions.Critical.ComplexGap.Transfer.Dyadic
