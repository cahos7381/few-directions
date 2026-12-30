/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.LatticeLift
public import Lift30.Incidence.CapDifference

/-!
# Lattice packing in an exact row with bounded collinearity
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Pointwise

namespace Directions.LatticeGap

open BandGap.Escape28.Shift BandGap.Lift

variable {I K : Type*} [Field K] [NumberField K] {σ : K →ₐ[ℚ] ℝ}
    {P : ℕ → Finset I} {Q : I → K × K} {N D : ℕ} {B : ℝ}

theorem difference_eq (Y : Finset ℂ) : (Y ×ˢ Y).image delta = Y - Y := by
  ext u
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact mem_sub.mpr ⟨_,(mem_product.mp he).2,_,(mem_product.mp he).1,rfl⟩
  intro h
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp h
  exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,rfl⟩

theorem Chart.finite_strip (σ : K →ₐ[ℚ] ℝ) (hD : 0 < D) (hB : 0 ≤ B)
    (C : Chart) (W A L : ℕ) :
    ∃ M : ℕ, ∀ Y, C.realizes σ D B Y → LineBound Y L →
      (∀ p ∈ Y, |p.re| ≤ W ∧ |p.im| ≤ ((A*Y.card : ℕ) : ℝ)) → Y.card ≤ M := by
  obtain ⟨H,hH⟩ := Chart.discrete σ hD hB C.loss
  refine ⟨LineBound.threshold L ((4*W*H+1)*(4*A*H+1)),?_⟩
  intro Y hr hg hb
  by_cases hn : Y.card = 0
  · simp [hn]
  apply LineBound.small hg
  have hs := hH C le_rfl Y hr
  rw [difference_eq] at hs
  have hd (u) (hu : u ∈ Y-Y) :
      |u.re| ≤ ((2*W : ℕ) : ℝ) ∧ |u.im| ≤ ((2*(A*Y.card) : ℕ) : ℝ) := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hu
    rw [Complex.sub_re,Complex.sub_im]
    constructor
    · exact ((abs_sub ..).trans (add_le_add (hb x hx).1 (hb y hy).1)).trans_eq
        (by push_cast; ring)
    exact ((abs_sub ..).trans (add_le_add (hb x hx).2 (hb y hy).2)).trans_eq
      (by push_cast; ring)
  apply (apart_card hs hd).trans
  rw [show 2*(2*W)*H+1=4*W*H+1 by ring,mul_assoc _ _ Y.card]
  apply Nat.mul_le_mul_left
  linarith only [Nat.pos_of_ne_zero hn]

theorem no_exterior_general {f : I → ℂ} {L : ℕ}
    (hf : FiniteTight P Q N) (ha : ArchTight P Q σ)
    (hn : Tendsto (fun T => (P T).card) atTop atTop)
    (hi : Function.Injective f) (hg : ∀ᶠ T in atTop, LineBound ((P T).image f) L)
    {W A : ℕ}
    (hb : ∀ᶠ T in atTop, ∀ i ∈ P T, |(f i).re| ≤ W ∧ |(f i).im| ≤ ((A*(P T).card : ℕ) : ℝ))
    (C : Chart) (hr : ∀ᶠ T in atTop, C.onSet σ Q f (P T)) (q : ℕ) :
    ∀ᶠ T in atTop, q*((P T).filter fun i => Exterior N (Q i)).card < (P T).card := by
  obtain ⟨D,hD,B,hB,hw⟩ := window_fraction hf ha q
  obtain ⟨M,hM⟩ := C.finite_strip σ hD hB W (A*(2*q)) L
  filter_upwards [hw,hg,hb,hr,hn.eventually (eventually_gt_atTop (2*q*M))]
    with T ht hgt hbt hrt hnt
  by_contra! hh
  obtain ⟨Z,hZ,hz,hwin⟩ := ht _ (filter_subset ..) hh (fun i hi => (mem_filter.mp hi).2)
  have hs : Z ⊆ P T := hZ.trans (filter_subset ..)
  have he := card_image_of_injective Z hi
  have hbox (p) (hp : p ∈ Z.image f) :
      |p.re| ≤ W ∧ |p.im| ≤ ((A*(2*q)*(Z.image f).card : ℕ) : ℝ) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have hh := hbt i (hs hi)
    refine ⟨hh.1, hh.2.trans ?_⟩
    rw [he,mul_assoc]
    exact_mod_cast Nat.mul_le_mul_left A hz
  have hbound := hM _ (Chart.realizes_of_window hrt hs hwin)
    (hgt.mono (image_subset_image hs)) hbox
  rw [he] at hbound
  exact hnt.not_ge (hz.trans (Nat.mul_le_mul_left _ hbound))

def ranks (r : ℕ) : Finset ℤ := Icc (-(r:ℤ)) r

@[simp] theorem ranks_card (r : ℕ) : (ranks r).card = 2*r+1 := by
  rw [ranks,Int.card_Icc]
  omega

theorem ranks_tendsto : Tendsto (fun r => (ranks r).card) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro r
  rw [ranks_card]
  change r ≤ 2*r+1
  omega

def point (v u : ℤ → ℝ) (i : ℤ) : ℂ := ⟨v i,u i⟩

theorem point_injective {v u : ℤ → ℝ} (h : Function.Injective v) :
    Function.Injective (point v u) :=
  fun _ _ he => h (congrArg Complex.re he)

theorem ranks_box {v u : ℤ → ℝ} (hv : ∀ i, |v i| ≤ 1) {b : ℝ}
    (hu : ∀ i, |u i| ≤ 2*|(i:ℝ)|+b) :
    ∀ᶠ r in atTop, ∀ i ∈ ranks r,
      |(point v u i).re| ≤ ((1:ℕ):ℝ) ∧ |(point v u i).im| ≤ ((2*(ranks r).card : ℕ) : ℝ) := by
  obtain ⟨R,hR⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop R] with r hr i hi
  have hh : |i| ≤ (r:ℤ) := abs_le.mpr (mem_Icc.mp hi)
  have hi' : |(i:ℝ)| ≤ (r:ℝ) := by exact_mod_cast hh
  have hr' : b ≤ (r:ℝ) := hR.le.trans (Nat.cast_le.mpr hr)
  rw [ranks_card,Nat.cast_one]
  refine ⟨hv i,(hu i).trans ?_⟩
  push_cast
  linarith only [hi',hr',Nat.cast_nonneg (α:=ℝ) r]

theorem rank_scarcity {Q : ℤ → K × K} {v u : ℤ → ℝ}
    (hf : ∀ N : ℕ, FiniteTight ranks Q N) (ha : ArchTight ranks Q σ)
    (hi : Function.Injective v) (hv : ∀ i, |v i| ≤ 1) {b : ℝ}
    (hu : ∀ i, |u i| ≤ 2*|(i:ℝ)|+b)
    (hg : ∃ L : ℕ, ∀ r : ℕ, LineBound ((ranks r).image (point v u)) L)
    (C : Chart) (hr : ∀ r : ℕ, C.onSet σ Q (point v u) (ranks r)) :
    ∀ N : ℕ, ∀ᶠ r in atTop,
      2*((ranks r).filter fun i => Exterior N (Q i)).card ≤ (ranks r).card := by
  obtain ⟨L,hg⟩ := hg
  intro N
  exact (no_exterior_general (hf N) ha ranks_tendsto (point_injective hi)
    (Eventually.of_forall hg) (ranks_box hv hu) C (Eventually.of_forall hr) 2).mono
    (fun _ h => h.le)

end Directions.LatticeGap
