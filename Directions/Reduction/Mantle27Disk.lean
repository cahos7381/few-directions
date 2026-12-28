module

public import Directions.Reduction.Mantle27Primitive
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Symmetric holomorphic continuation of the endpoint primitives
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open scoped ComplexConjugate

/-- The real field has a holomorphic, conjugation-symmetric continuation throughout
the open disk. No condition is imposed on the two real endpoints. -/
def DiskField (R : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 R) ∧
    (∀ z : ℂ, ‖z‖ < R → F (conj z) = conj (F z)) ∧
    (∀ x : ℝ, |x| < R → F x = (f x : ℂ))

variable {R : ℝ} {f g : ℝ → ℝ}

theorem DiskField.const (R a : ℝ) : DiskField R (fun _ => a) :=
  ⟨fun _ => a,differentiableOn_const _,fun _ _ => (Complex.conj_ofReal _).symm,fun _ _ => rfl⟩

theorem DiskField.coordinate (R : ℝ) : DiskField R (fun x => x) :=
  ⟨fun z => z,differentiableOn_id,fun _ _ => rfl,fun _ _ => rfl⟩

theorem DiskField.congr (hf : DiskField R f) (he : ∀ x, |x| < R → f x = g x) :
    DiskField R g := by
  obtain ⟨F,h₁,h₂,h₃⟩ := hf
  exact ⟨F,h₁,h₂,fun x hx => (h₃ x hx).trans (congrArg Complex.ofReal (he x hx))⟩

theorem DiskField.add (hf : DiskField R f) (hg : DiskField R g) :
    DiskField R (fun x => f x + g x) := by
  obtain ⟨F,h₁,h₂,h₃⟩ := hf
  obtain ⟨G,h₄,h₅,h₆⟩ := hg
  refine ⟨fun z => F z + G z,h₁.fun_add h₄,?_,?_⟩
  · intro z hz
    dsimp only
    rw [h₂ z hz,h₅ z hz,map_add]
  intro x hx
  dsimp only
  rw [h₃ x hx,h₆ x hx,Complex.ofReal_add]

theorem DiskField.sub (hf : DiskField R f) (hg : DiskField R g) :
    DiskField R (fun x => f x - g x) := by
  obtain ⟨F,h₁,h₂,h₃⟩ := hf
  obtain ⟨G,h₄,h₅,h₆⟩ := hg
  refine ⟨fun z => F z - G z,h₁.fun_sub h₄,?_,?_⟩
  · intro z hz
    dsimp only
    rw [h₂ z hz,h₅ z hz,map_sub]
  intro x hx
  dsimp only
  rw [h₃ x hx,h₆ x hx,Complex.ofReal_sub]

theorem DiskField.mul (hf : DiskField R f) (hg : DiskField R g) :
    DiskField R (fun x => f x * g x) := by
  obtain ⟨F,h₁,h₂,h₃⟩ := hf
  obtain ⟨G,h₄,h₅,h₆⟩ := hg
  refine ⟨fun z => F z * G z,h₁.fun_mul h₄,?_,?_⟩
  · intro z hz
    dsimp only
    rw [h₂ z hz,h₅ z hz,map_mul]
  intro x hx
  dsimp only
  rw [h₃ x hx,h₆ x hx,Complex.ofReal_mul]

private def primitiveComplex (n : ℕ) (z : ℂ) :=
  z^(n+1) / (n+1:ℂ) * (Complex.log z - (n+1:ℂ)⁻¹)

private theorem primitiveComplex_conj (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    primitiveComplex n (conj z) = conj (primitiveComplex n z) := by
  have h : z.arg ≠ Real.pi := (Complex.arg_lt_pi_iff.mpr (Or.inl hz.le)).ne
  simp [primitiveComplex,Complex.log_conj z h]

private theorem primitiveComplex_real (n : ℕ) {x : ℝ} (hx : 0 < x) :
    primitiveComplex n x = (logPrimitive n x : ℂ) := by
  simp [primitiveComplex,logPrimitive,Complex.ofReal_log hx.le]

theorem diskField_primitive (n : ℕ) {a : ℝ} (ha : |a| ≤ 1) :
    DiskField R (fun x => logPrimitive n (R + a*x)) := by
  let L := fun z : ℂ => (R:ℂ) + (a:ℂ)*z
  have hL : DifferentiableOn ℂ L (Metric.ball 0 R) := by unfold L; fun_prop
  have hp (z : ℂ) (hz : ‖z‖ < R) : 0 < (L z).re := by
    have h₀ : |a*z.re| < R := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans_lt
        ((Complex.abs_re_le_norm z).trans_lt hz)
    simp only [L,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero]
    linarith only [(abs_lt.mp h₀).1]
  have hlog := hL.clog (fun z hz => Complex.mem_slitPlane_iff.mpr
    (Or.inl (hp z (by simpa using hz))))
  refine ⟨fun z => primitiveComplex n (L z), ((hL.fun_pow (n+1)).div_const _).fun_mul
    (hlog.fun_sub (differentiableOn_const _)),?_,?_⟩
  · intro z hz
    have he : L (conj z) = conj (L z) := by simp [L]
    dsimp only
    rw [he,primitiveComplex_conj n (hp z hz)]
  intro x hx
  have h₀ := hp x (by simpa using hx)
  have he : L x = ((R + a*x:ℝ):ℂ) := by simp [L]
  rw [he,Complex.ofReal_re] at h₀
  dsimp only
  rw [he,primitiveComplex_real n h₀]

end Directions.Mantle
