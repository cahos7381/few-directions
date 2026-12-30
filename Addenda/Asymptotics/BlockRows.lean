module

public import Addenda.Asymptotics.BlockChord
public import Addenda.Asymptotics.Escape28Power

/-!
# The same simultaneous inequalities on every actual row of the disk
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace Directions.BandGap.Escape28.Radial.Blocks
open Slab Trace

variable {L u v : ℝ} {k : NNReal} {R : Measure ℝ}

theorem push_sum (xs : List (Measure ℝ)) :
    (xs.map (push k u v)).sum = push k u v xs.sum := by
  induction xs with
  | nil => simp [push]
  | cons x xs ih => rw [List.map_cons,List.sum_cons,List.sum_cons,ih,push_plus]

theorem scale_profile [IsFiniteMeasure R] (hu : 0 ≤ u)
    (xs : List (Measure ℝ)) (hx : xs.sum ≤ R) (v d a : ℝ) (e : Bool) :
    let ys := profile ((k:ℝ)*u*L) (push k u v R) (xs.map (push k u v))
    let zs := profile L R xs
    crossed ys = (k:ℝ)^2*u*crossed zs ∧
    payment d a e ys = (k:ℝ)^2*u*payment d a e zs := by
  induction xs generalizing d e with
  | nil => simp [profile,crossed,payment]
  | cons x xs ih =>
    rw [List.sum_cons] at hx
    have := isFiniteMeasure_of_le _ ((Measure.le_add_right (le_refl x)).trans hx)
    obtain ⟨hc,hp⟩ := ih ((Measure.le_add_left le_rfl).trans hx) (d-1) (!e)
    simp only [List.map_cons,profile,push_sum,crossed,payment,push_mass,push_energy _ _ hu,hc,hp]
    constructor <;> ring

theorem AllBlocks.scale [IsFiniteMeasure R] (h : AllBlocks L R)
    (hu : 0 < u) (hk : 0 < k) (v : ℝ) :
    AllBlocks ((k:ℝ)*u*L) (push k u v R) := by
  intro μ hs ts ht hm
  have : IsFiniteMeasure (push k u v R) := by unfold push; infer_instance
  have := isFiniteMeasure_of_le _ hs
  let F := push k⁻¹ u⁻¹ (-(u⁻¹*v))
  have hk' : 0 < (k:ℝ) := hk
  have h₁ : F μ ≤ R := by
    have hh := (push_split (k := k⁻¹) (a := u⁻¹) (b := -(u⁻¹*v)) hs).1
    rwa [unpush hu hk] at hh
  let ts' := ts.map (fun t => (k:ℝ)⁻¹*t)
  have ht' : ∀ t ∈ ts', 0 ≤ t := by
    intro t htt
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp htt
    exact mul_nonneg (inv_pos.mpr hk').le (ht _ hz)
  have hm' : ts'.sum = mass (F μ) := by
    unfold F ts'
    rw [push_mass,NNReal.coe_inv,← hm]
    simpa using List.sum_map_mul_left ts (fun t => t) (k:ℝ)⁻¹
  obtain ⟨xs,hx,hmap,hfe⟩ := h _ h₁ _ ht' hm'
  refine ⟨xs.map (push k u v),?_,?_,?_⟩
  · rw [push_sum,hx]
    exact repush hu hk v μ
  · calc
      _ = (xs.map mass).map (fun t => (k:ℝ)*t) := by
        simp only [List.map_map,Function.comp_def,push_mass]
      _ = ts := by
        rw [hmap]
        simp [ts',List.map_map,Function.comp_def,mul_inv_cancel_left₀ hk'.ne']
  intro P Q hpq d a hd ha ha' e
  have := isFiniteMeasure_of_le _ ((Measure.le_add_right (μ := P) le_rfl).trans hpq.le)
  have := isFiniteMeasure_of_le _ ((Measure.le_add_left (μ := Q) le_rfl).trans hpq.le)
  have he : F P+F Q = F μ := by unfold F; rw [← push_plus,hpq]
  have hcost (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      energy ρ ρ = (k:ℝ)^2*u*energy (F ρ) (F ρ) := by
    have : IsFiniteMeasure (F ρ) := by unfold F push; infer_instance
    rw [← push_energy (k := k) (b := v) _ _ hu.le]
    unfold F
    rw [repush hu hk]
  obtain ⟨hc,hp⟩ := scale_profile (L := L) (k := k) hu.le xs (hx.le.trans h₁) v d a e
  rw [hc,hp,hcost P,hcost Q]
  linarith only [mul_le_mul_of_nonneg_left (hfe _ _ he _ _ hd ha ha' e)
    (show 0 ≤ (k:ℝ)^2*u by positivity)]

theorem all_zero (L : ℝ) (ts : List ℝ) (ht : ∀ t ∈ ts, 0 ≤ t) (hm : ts.sum = 0) :
    ∃ xs : List (Measure ℝ), xs.sum = 0 ∧ xs.map mass = ts ∧
    Feasible 0 (profile L 0 xs) ∧ debt (profile L 0 xs) = 0 ∧
    crossed (profile L 0 xs) = base (profile L 0 xs) := by
  induction ts with
  | nil => exact ⟨[],rfl,rfl,.nil le_rfl,rfl,rfl⟩
  | cons t ts ih =>
    rw [List.sum_cons] at hm
    have ht' : ∀ u ∈ ts, 0 ≤ u := fun u hu => ht u (List.mem_cons_of_mem _ hu)
    have h₀ := ht t List.mem_cons_self
    have h₁ := List.sum_nonneg ht'
    have ht0 : t = 0 := by linarith
    obtain ⟨xs,hx,hmap,hf,hd,hc⟩ := ih ht' (by linarith)
    refine ⟨0::xs,by simp [hx],by simp [mass,hmap,ht0],?_,?_,?_⟩
    · rw [profile,hx]
      refine Feasible.cons ?_ ?_ ?_ ?_ ?_ hf <;>
        simp [mass,energy,crossed,base,hd,hc]
    · simp [profile,debt,mass,energy,hd]
    · simp [profile,crossed,base,hd,hc,hx,energy]

theorem zero_blocks (L : ℝ) : AllBlocks L 0 := by
  intro μ hs ts ht hm
  have he := le_antisymm hs (Measure.zero_le μ)
  subst μ
  obtain ⟨xs,hx,hmap,hf,_⟩ := all_zero L ts ht (by simpa [mass] using hm)
  refine ⟨xs,hx,hmap,?_⟩
  intro P Q _ d a hd ha ha' e
  exact (hf.mono (div_nonneg (add_nonneg (energy_nonneg ..) (energy_nonneg ..))
    (by norm_num))).dual hd ha ha' e

theorem row_blocks (b s y : ℝ) : AllBlocks (cost s) (row b s y) := by
  rcases le_or_gt (widthSq b s y) 0 with hh|hh
  · rw [row_empty hh]
    exact zero_blocks _
  rw [row_eq hh,← row_cost hh]
  have hk : 0 < multiple b s y := by
    change 0 < width b s y*(2/π)
    exact mul_pos (row_normal hh).1 (by positivity)
  exact (chord_blocks ⟨hh,width_le ..⟩ (by
    rw [mul_div_cancel₀ _ (by positivity : 2*widthSq b s y ≠ 0)])).scale
    (row_normal hh).1 hk _

end Directions.BandGap.Escape28.Radial.Blocks

namespace Directions

open Slab Trace Kinetic BandGap.Escape28.Radial BandGap.Escape28.Radial.Blocks

theorem jamison_escape_blocks :
    ∃ (ρ : Measure (ℝ × ℝ)) (Λ : Measure ℝ), IsProbabilityMeasure ρ ∧ IsFiniteMeasure Λ ∧
      ρ ≪ volume ∧ Λ ≪ volume ∧ Setting ρ Λ Λ 1 ∧ Slab.mass Λ = 83/50 ∧ Slab.mass Λ < 5/3 ∧
      ∀ b : ℝ, ∀ᵐ z ∂Trace.Chord.parameterArea,
        let L := lineDensity Λ z.1
        let R := Trace.CutKernel.field (lowered ρ b) 1 z
        Cascade L R ∧ AllBlocks L R := by
  refine ⟨plane 0,angles,probability,finite_angles,planar_ac 0,angles_ac,jamison_escape_disk,
    angle_mass,by rw [angle_mass]; norm_num,?_⟩
  intro b
  rw [shifted_plane]
  have hh : ∀ᵐ z ∂Trace.Chord.parameterArea, lineDensity angles z.1 = cost z.1 :=
    Measure.quasiMeasurePreserving_fst.ae cost_ae
  filter_upwards [field_equal b,hh] with z hz hd
  rw [hz,hd]
  exact ⟨row_cascade b _ _,row_blocks b _ _⟩

end Directions
