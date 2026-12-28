module

public import Directions.Rotation.Kinetic27Cell

/-!
# Rational subdivisions away from the pivot
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {ρ : Measure Plane} [IsFiniteMeasure ρ] {σ : Measure ℝ} {s d a C w D R : ℝ}
    {b : ℝ → ℝ} {X Y : Set ℝ}

def RowDerivatives (ρ : Measure Plane) (b : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ X, Horizon X → ∃ c : ℝ, HasDerivAt (fun t => weight ρ t (b t) X) c s

theorem row_derivatives_ae [IsFiniteMeasure σ] (ho : ObservationBound ρ σ)
    (hb : Controlled σ a (fun s => level ρ s (b s))) (ha : σ ≪ volume) :
    ∀ᵐ s : ℝ, RowDerivatives ρ b s := by
  have : Countable {X : Set ℝ // Horizon X} := horizon_countable.to_subtype
  filter_upwards [ae_all_iff.mpr (fun X : {X : Set ℝ // Horizon X} =>
    (control_weight ho hb X.property.meas).differentiable ha)] with s h
  exact fun X hx => ⟨_,h ⟨X,hx⟩⟩

theorem relative_join {r : ℝ} (hx : MeasurableSet X)
    (hl : Relative (vertical ρ s a (X ∩ Iic r)) C)
    (hr : Relative (vertical ρ s a (X ∩ Ioi r)) C) : Relative (vertical ρ s a X) C := by
  rw [show vertical ρ s a X = _ from funext (vertical_split ρ s a hx r)]
  exact hl.add hr

theorem bounded_relative (hd : HasDerivAt b d s) (ha : RowDerivatives ρ b s)
    (hc : 1 < C) (hw : 0 < w) (hR : 2*w*(C+1) ≤ (C-1)*D)
    (n : ℕ) (hx : Horizon X) (hr : ∀ x ∈ X, D ≤ |x+d|)
    (L : ℝ) (hb : ∀ x ∈ X, L ≤ x ∧ x ≤ L+n*(w/2)) :
    Relative (vertical ρ s (b s) X) C := by
  induction n generalizing X L with
  | zero =>
    obtain ⟨c,h⟩ := ha _ hx
    refine cell_relative hd hx.meas h hc hw hR hr ?_
    intro x h₁ y h₂
    have hx' := hb x h₁
    have hy' := hb y h₂
    simp only [Nat.cast_zero,zero_mul,add_zero] at hx' hy'
    rw [abs_le]; constructor <;> linarith
  | succ n ih =>
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show L+w/2 < L+w by linarith)
    refine relative_join (r := (q:ℝ)) hx.meas ?_ ?_
    · obtain ⟨c,h⟩ := ha _ (hx.lower q)
      refine cell_relative hd (hx.lower q).meas h hc hw hR (fun x h => hr x h.1) ?_
      intro x h₁ y h₂
      rw [abs_le]
      constructor <;> linarith only [hq',(hb x h₁.1).1,(hb y h₂.1).1,
        mem_Iic.mp h₁.2,mem_Iic.mp h₂.2]
    refine ih (hx.upper q) (fun x h => hr x h.1) (L+w/2) ?_
    intro x h
    obtain ⟨_,ht⟩ := hb x h.1
    rw [Nat.cast_succ] at ht
    exact ⟨(hq.trans (mem_Ioi.mp h.2)).le,by linarith only [ht]⟩

theorem vertical_eq_ae (hr : ∀ᵐ p ∂ρ, p.1 ∈ X ↔ p.1 ∈ Y)
    (hx : MeasurableSet X) (hy : MeasurableSet Y) :
    vertical ρ s a X = vertical ρ s a Y := by
  have he (z : ℝ) : weight ρ s z X = weight ρ s z Y := by
    apply measureReal_congr
    filter_upwards [hr] with p hp
    exact and_congr_right fun _ => hp
  funext h
  rw [vertical_secant hx,vertical_secant hy,he,he]

theorem away_relative (hd : HasDerivAt b d s) (ha : RowDerivatives ρ b s)
    (hp : HorizontalBound ρ R) (hx : Horizon X)
    (hc : 1 < C) (hD : 0 < D) (hr : ∀ x ∈ X, D ≤ |x+d|) :
    Relative (vertical ρ s (b s) X) C := by
  obtain ⟨r,hr'⟩ := exists_nat_gt R
  let q : ℚ := r
  have hq : R < (q:ℝ) := by simpa [q] using hr'
  let Y := X ∩ Iic (q:ℝ) ∩ Ioi ((-q:ℚ):ℝ)
  have hy : Horizon Y := (hx.lower q).upper (-q)
  have he : ∀ᵐ p ∂ρ, p.1 ∈ X ↔ p.1 ∈ Y := by
    filter_upwards [hp] with p h
    have hz := abs_lt.mp (h.trans_lt hq)
    dsimp [Y]
    rw [Rat.cast_neg]
    exact ⟨fun h => ⟨⟨h,hz.2.le⟩,hz.1⟩,fun h => h.1.1⟩
  rw [vertical_eq_ae he hx.meas hy.meas]
  let w := (C-1)*D/(2*(C+1))
  have h₁ : 0 < C-1 := sub_pos.mpr hc
  have h₂ : 0 < C+1 := by linarith
  have hw : 0 < w := div_pos (mul_pos h₁ hD) (by positivity)
  have hR : 2*w*(C+1) ≤ (C-1)*D := by
    rw [show 2*w*(C+1) = w*(2*(C+1)) by ring,show w = _ from rfl,
      div_mul_cancel₀ _ (by positivity : 2*(C+1) ≠ 0)]
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(q:ℝ)/(w/2))
  rw [div_lt_iff₀ (by positivity)] at hn
  refine bounded_relative hd ha hc hw hR n hy (fun x h => hr x h.1.1) (-(q:ℝ)) ?_
  intro x h
  have hl := mem_Ioi.mp h.2
  rw [Rat.cast_neg] at hl
  exact ⟨hl.le,by linarith only [mem_Iic.mp h.1.2,hn]⟩

end Directions.Kinetic
