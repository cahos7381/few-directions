/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.ToricSaturation

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The power growth coefficient is exactly the lattice coefficient times the phase order. -/

namespace ComplexGap

namespace Toric

open Label
open scoped Pointwise Topology

variable {L : Finset ℂ} {d f m n : ℕ} {q : Fin d → ℂ} {B : Finset (Grid d)}

open Shape

theorem Coordinates.sandwich (h : Coordinates L q f B) :
    ∃ m : ℕ, ∀ n : ℕ, ((insert 1 L)^n).card≤f*(n • B).card ∧
      f*(n • B).card≤((insert 1 L)^(n+m)).card := by
  obtain ⟨m,a,_,ha,hm⟩ := uniform_denominator h.nonzero (E:=phases f)
    (fun z hz => h.roots z ((phase_iff h.pos).mp hz))
  refine ⟨m,fun n => ?_⟩
  rw [←h.saturation_card]
  constructor
  · apply card_le_card
    exact fun z hz => Finset.mem_mul.mpr ⟨1,one_phase h.pos,z,hz,one_mul _⟩
  rw [←card_image_of_injective _ (mul_right_injective₀ ha)]
  apply card_le_card
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,z,hz,rfl⟩ := Finset.mem_mul.mp hy
  rw [←mul_assoc,add_comm,pow_add]
  exact mul_mem_mul (hm t ht) hz

theorem transfer {κ : ℝ} {u v : ℕ → ℕ}
    (ht : Tendsto (fun n : ℕ => (u n:ℝ)/(n:ℝ)^d) atTop (𝓝 κ))
    (hs : ∀ n : ℕ,v n≤f*u n ∧ f*u n≤v (n+m)) :
    Tendsto (fun n : ℕ => (v n:ℝ)/(n:ℝ)^d) atTop (𝓝 (f*κ)) := by
  have hf : Tendsto (fun n : ℕ => (↑(f*u n):ℝ)/(n:ℝ)^d) atTop (𝓝 (f*κ)) := by
    simpa only [Nat.cast_mul,←mul_div_assoc] using ht.const_mul (f:ℝ)
  have ha : Tendsto (fun n : ℕ => (↑(f*u n):ℝ)/(↑(n+m):ℝ)^d) atTop (𝓝 (f*κ)) := by
    have hh := (Wulff.vanishes m).const_add 1
    rw [add_zero] at hh
    have hr := hf.div (hh.pow d) (by simp)
    rw [one_pow,div_one] at hr
    apply hr.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Pi.div_apply,div_div,Nat.cast_add,←mul_pow,mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
  apply (tendsto_add_atTop_iff_nat m).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ha (hf.comp (tendsto_add_atTop_nat m))
  · exact fun n => div_le_div_of_nonneg_right (Nat.cast_le.mpr (hs n).2) (by positivity)
  exact fun n => div_le_div_of_nonneg_right (Nat.cast_le.mpr (hs (n+m)).1) (by positivity)

theorem Coordinates.growth (h : Coordinates L q f B) (hd : 0<d) :
    ∃ κ : ℝ, 0<κ ∧ Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 κ) ∧
      Shape.Asymptotic L d ((f:ℝ)*κ) := by
  obtain ⟨κ,hκ,ht⟩ := Lattice.growth hd h.origin h.generate
  obtain ⟨m,hm⟩ := h.sandwich
  exact ⟨κ,hκ,ht,transfer (u:=fun n => (n • B).card) (v:=fun n => ((insert 1 L)^n).card) ht hm⟩

end Toric

end ComplexGap

end Directions.Critical
