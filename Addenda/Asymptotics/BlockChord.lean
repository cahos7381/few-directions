module

public import Addenda.Asymptotics.Telescope
public import Addenda.Asymptotics.BlockDual

/-!
# Arbitrary finite lists of prescribed block masses

The partition is built before the signs or the dual prices are specified.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Directions.BandGap.Escape28.Radial.Blocks
open Slab Trace

variable {W L t : ℝ} {μ ν R : Measure ℝ}

def profile (L : ℝ) (R : Measure ℝ) : List (Measure ℝ) → List Layer
  | [] => []
  | x::xs => ⟨L*mass x, energy x R, energy xs.sum x⟩ :: profile L R xs

def AllBlocks (L : ℝ) (R : Measure ℝ) : Prop :=
  ∀ μ : Measure ℝ, μ ≤ R → ∀ ts : List ℝ, (∀ t ∈ ts, 0 ≤ t) → ts.sum = mass μ →
  ∃ xs : List (Measure ℝ), xs.sum = μ ∧ xs.map mass = ts ∧
    ∀ P Q : Measure ℝ, P+Q = μ → ∀ d a : ℝ, 0 ≤ d → 0 ≤ a → a ≤ 1 → ∀ e : Bool,
    crossed (profile L R xs) ≤
      (1-a)*((energy P P+energy Q Q)/2) + payment d a e (profile L R xs)

theorem chord_add (hμ : μ ≤ chord W) (hν : ν ≤ chord W) (hR : R ≤ chord W) :
    energy (μ+ν) R = energy μ R+energy ν R := by
  have := isFiniteMeasure_of_le _ hμ
  have := isFiniteMeasure_of_le _ hν
  have := isFiniteMeasure_of_le _ hR
  have hh := energy_add_first (centre_bounded hμ) (centre_bounded hν) (centre_bounded hR)
  unfold zeroCentre at hh
  rw [← push_plus] at hh
  simpa only [push_energy _ _ zero_le_one,NNReal.coe_one,one_pow,one_mul] using hh

theorem chord_cross (hμ : μ ≤ chord W) (hν : ν ≤ chord W) :
    energy μ ν ≤ energy ν (chord W) := by
  have := isFiniteMeasure_of_le _ hμ
  have := isFiniteMeasure_of_le _ hν
  have hh := energy_comm (centre_bounded hν) (centre_bounded (le_refl (chord W)))
  have ht : energy ν (chord W) = energy (chord W) ν := by
    simpa only [zeroCentre,push_energy _ _ zero_le_one,NNReal.coe_one,one_pow,one_mul] using hh
  have hx : chord W-μ ≤ chord W := Measure.sub_le
  have he := chord_add hx hμ hν
  rw [Measure.sub_add_cancel_of_le hμ] at he
  rw [ht,he]
  exact le_add_of_nonneg_left (energy_nonneg ..)

theorem chord_seen (h : W ∈ Ioc (0:ℝ) 1) (hL : 83/50 ≤ 2*W*L) (hs : μ ≤ chord W) :
    energy μ (chord W) ≤ L*mass μ := by
  have := isFiniteMeasure_of_le _ hs
  have hW : W ∈ Icc (0:ℝ) 1 := ⟨h.1.le,h.2⟩
  have hh := center_cost (μ := μ) hW (z := 0) le_rfl (by simpa [chord] using hs)
  have hv : G W 0 ≤ L := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*W by linarith [h.1])
    have hc := cubic_square W 0
    rw [show A W 0 = 0 by norm_num [A],add_zero] at hc
    linarith only [hc,hL,sq_nonneg (W*(1-0)^2-3*(1-W))]
  exact hh.trans ((mul_le_mul_of_nonneg_left hv (mass_pos μ)).trans_eq (mul_comm ..))

theorem partition (h : W ∈ Ioc (0:ℝ) 1) (hL : 83/50 ≤ 2*W*L)
    (hs : μ ≤ chord W) (ts : List ℝ) (ht : ∀ t ∈ ts, 0 ≤ t) (hm : ts.sum = mass μ) :
    ∃ xs : List (Measure ℝ), xs.sum = μ ∧ xs.map mass = ts ∧
      debt (profile L (chord W) xs) = L*mass μ-energy μ (chord W) ∧
      Feasible (reserve W (mass μ)) (profile L (chord W) xs) := by
  have hW : W ∈ Icc (0:ℝ) 1 := ⟨h.1.le,h.2⟩
  induction ts generalizing μ with
  | nil =>
    have := isFiniteMeasure_of_le _ hs
    have hz : μ = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [← measureReal_eq_zero_iff]
      exact hm.symm
    subst μ
    refine ⟨[],rfl,rfl,?_,Feasible.nil (reserve_nonneg hW hs)⟩
    simp [profile,debt,mass,energy]
  | cons t ts ih =>
    rw [List.sum_cons] at hm
    have ht₀ := ht t List.mem_cons_self
    have ht' : ∀ u ∈ ts, 0 ≤ u := fun u hu => ht u (List.mem_cons_of_mem _ hu)
    have ht₁ := List.sum_nonneg ht'
    have ht₂ : ts.sum ≤ mass μ := by linarith
    let ν := sliceMiddle μ ts.sum
    let x := μ-ν
    have hv : ν ≤ μ := middle_le _ _
    have hv' : ν ≤ chord W := hv.trans hs
    have hx : x ≤ chord W := Measure.sub_le.trans hs
    have := isFiniteMeasure_of_le _ hv'
    have := isFiniteMeasure_of_le _ hx
    have he : x+ν = μ := Measure.sub_add_cancel_of_le hv
    have he' : energy μ (chord W) = energy x (chord W)+energy ν (chord W) := by
      simpa only [he] using chord_add hx hv' le_rfl
    obtain ⟨hmv,hc,hb⟩ := centered_step h hL hs ht₁ ht₂
    change mass ν = ts.sum at hmv
    have hmx : mass x = t := by
      have hh := mass_add x ν
      rw [he,hmv] at hh
      linarith
    obtain ⟨xs,hsum,hmap,hd,hf⟩ := ih hv' ht' hmv.symm
    refine ⟨x::xs,by rw [List.sum_cons,hsum,he],by rw [List.map_cons,hmap,hmx],?_,?_⟩
    · rw [profile,debt,hd,he']
      simp only [hmx,hmv,← hm]
      ring
    rw [profile,hsum]
    have hmr : reserve W (mass ν) ≤ reserve W (mass μ) := by
      apply reserve_mono hW (mass_pos _) (hmv.le.trans ht₂)
      simpa only [chord_mass hW] using mass_mono hs
    refine Feasible.cons (energy_nonneg ..) (chord_seen h hL hx) (chord_cross hv' hx)
      ?_ ?_ (hf.mono hmr)
    · change energy ν x ≤ _
      rw [hd,hmv]
      change energy ν (chord W)+energy ν x/2 ≤ _ at hc
      have hz := energy_nonneg ν (chord W)
      have hz' := energy_nonneg ν x
      linarith only [hc,hz,hz']
    rw [base,crossed,hd,hmv]
    change energy ν (chord W)+energy ν x ≤ _ at hb
    have hh := hf.signed
    rw [hmv] at hh
    change energy ν x + _ ≤ _
    linarith only [hh,hb]

theorem chord_blocks (h : W ∈ Ioc (0:ℝ) 1) (hL : 83/50 ≤ 2*W*L) :
    AllBlocks L (chord W) := by
  intro μ hs ts ht hm
  obtain ⟨xs,hx,ht',_,hf⟩ := partition h hL hs ts ht hm
  refine ⟨xs,hx,ht',?_⟩
  intro P Q hpq d a hd ha ha' e
  have hr := reserve_floor ⟨h.1.le,h.2⟩ (hpq.le.trans hs)
  rw [hpq] at hr
  exact (hf.mono hr).dual hd ha ha' e

end Directions.BandGap.Escape28.Radial.Blocks
