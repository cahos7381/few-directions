/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.RepairEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}

def incidence (x : State B) (i j : ℤ) := watch x ((system B).timeOf x i j)

def unscaled (x : State B) := Recover.readX (incidence x) ((system B).speed x)

def X (x : State B) := Gauge.frame ((system B).speed x) (unscaled x)
def Y (x : State B) (i : ℤ) := (X x i - X x 0) * incidence x i 0

/-- Only the secant equation, opposite horizontal order and sparse fibers
are needed to fix the horizontal gauge at each spatial origin. -/
structure AffineData (x : State B) (z u : ℤ → ℝ) : Prop where
  inj : Injective ((system B).speed x)
  opposite : Opposite z ((system B).speed x)
  matchTime : ∀ i k, u i-u k = (z i-z k)*incidence x i k
  small : ∀ i j, {k | k ≠ i ∧ incidence x k i = watch x j}.Finite

theorem Recovered.affineData (h : Recovered x z u) (hr : Readable x)
    (hi : Injective ((system B).speed x)) : AffineData x z u := by
  obtain ⟨_,_,hh⟩ := hr
  have hf := (hh.model h.regular h.many).1.geometry.sparse
  have he (a b : ℤ) (hne : a ≠ b) :
      (system B).timeOf x a b = ((system B).grid x).hit a b :=
    hh.single.timeOf_eq (h.regular.typical.moves.contacts (hi.ne hne))
  refine ⟨hi,fun {_ _} h' => h.horizontal h',?_,?_⟩
  · intro a b
    by_cases hne : a=b
    · simp [hne]
    rw [incidence,he a b hne]
    exact h.meets (hi.ne hne)
  intro a b
  refine (hf a b).subset ?_
  rintro k ⟨hk,hh⟩
  refine ⟨hi.ne hk,?_⟩
  rwa [incidence,he k a hk] at hh

namespace AffineData

theorem horizontal (h : AffineData x z u) : Injective z := h.opposite.injective h.inj

theorem ratio (h : AffineData x z u) (i : ℤ) :
    ∀ᶠ k : ℕ in atTop, Recover.readRatio (incidence x) i k =
      (z i-z 0)/(z k-z 0) := by
  obtain ⟨N,hN⟩ := (h.small 0 ((system B).timeOf x i 0)).bddAbove
  filter_upwards [eventually_gt_atTop N.natAbs] with k hk
  have hk₀ : (k:ℤ) ≠ 0 := by omega
  have hn : incidence x k 0 ≠ incidence x i 0 := by
    intro he
    have := hN (show (k:ℤ) ∈ {a | a ≠ 0 ∧
      incidence x a 0 = watch x ((system B).timeOf x i 0)} from ⟨hk₀,he⟩)
    omega
  have ht : (incidence x k 0-incidence x i k)*(z k-z 0) =
      (z i-z 0)*(incidence x i 0-incidence x i k) := by
    linear_combination h.matchTime i 0 - h.matchTime k 0 - h.matchTime i k
  have hne := sub_ne_zero.mpr (h.horizontal.ne hk₀)
  have hd : incidence x i 0-incidence x i k ≠ 0 := by
    intro he
    rw [he,mul_zero] at ht
    exact hn ((sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hne)).trans (sub_eq_zero.mp he).symm)
  exact (div_eq_div_iff hd hne).mpr ht

theorem raw (h : AffineData x z u) (i : ℤ) :
    Recover.raw (incidence x) i = (z i-z 0)/(z 1-z 0) := by
  by_cases hi : i=0
  · simp [Recover.raw,hi]
  rw [Recover.raw,ite_eq_right hi]
  apply Tendsto.limsup_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [h.ratio i,h.ratio 1,eventually_gt_atTop 0]
    with k hk h₁ hk'
  rw [hk,h₁,div_div_div_cancel_right₀ (sub_ne_zero.mpr (h.horizontal.ne (by omega)))]

theorem scaled (h : AffineData x z u) :
    ∃ a b : ℝ, 0 < a ∧ ∀ i, unscaled x i = a*z i+b := by
  rcases lt_or_gt_of_ne (h.inj.ne (show (0:ℤ) ≠ 1 by decide)) with he|he
  · have hv := h.opposite he
    refine ⟨-(z 1-z 0)⁻¹,(z 1-z 0)⁻¹ * z 0,neg_pos.mpr (inv_lt_zero.mpr (sub_neg.mpr hv)),?_⟩
    intro i
    rw [unscaled,Recover.readX,ite_eq_left he,h.raw,div_eq_inv_mul]
    ring
  have hv := h.opposite he
  refine ⟨(z 1-z 0)⁻¹,-((z 1-z 0)⁻¹ * z 0),inv_pos.mpr (sub_pos.mpr hv),?_⟩
  intro i
  rw [unscaled,Recover.readX,ite_eq_right he.not_gt,h.raw,div_eq_inv_mul]
  ring

theorem framed (h : AffineData x z u) : X x = Gauge.frame ((system B).speed x) z := by
  obtain ⟨a,b,ha,hv⟩ := h.scaled
  have ho : Opposite (unscaled x) ((system B).speed x) := by
    intro i k hi
    rw [hv,hv]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (h.opposite hi) ha) _
  exact funext (Gauge.frame_move (e:=Equiv.refl ℤ) h.opposite ho h.inj (fun _ => rfl) hv)

theorem formulas (h : AffineData x z u) :
    ∃ a b : ℝ, 0 < a ∧ (∀ i, X x i = a*z i+b) ∧ (∀ i, Y x i = a*(u i-u 0)) := by
  obtain ⟨a,b,ha,hb⟩ := Gauge.frame_pos h.opposite h.inj
  rw [←h.framed] at hb
  refine ⟨a,b,ha,hb,?_⟩
  intro i
  rw [Y,hb,hb,h.matchTime]
  ring

theorem oriented (h : AffineData x z u) : Opposite (X x) ((system B).speed x) := by
  obtain ⟨a,b,ha,hb,_⟩ := h.formulas
  intro i j hi
  rw [hb,hb]
  exact add_lt_add_left (mul_lt_mul_of_pos_left (h.opposite hi) ha) _

theorem intercepts (h : AffineData x z u) (i j : ℤ) :
    Y x i - Y x j = (X x i-X x j)*incidence x i j := by
  obtain ⟨a,b,_,hv,hu⟩ := h.formulas
  rw [hu,hu,hv,hv,←mul_sub,sub_sub_sub_cancel_right,h.matchTime]
  ring

end AffineData
end Drawing
end Directions.BandGap.Lift.Rank.Wild
