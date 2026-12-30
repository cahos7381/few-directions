module

public import Lift30.Local.LocalChart

public import Lift30.Local.LocalSupport

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Archimedean embeddings forced by a power law on a horizontal projection

The rigidity input is the real formal perturbation theorem. There is
no boundedness assumption on the second conjugate coordinate.
-/

@[expose] public section
noncomputable section
open Lift30 MeasureTheory
namespace Directions.BandGap.Lift

variable {K I J : Type*} [Field K]
variable {v u : I → ℝ} {t : J → ℝ} {E : I → I → J → Prop}

theorem complex_clock_rigidity (h : ClockRigidity v t E) :
    ClockRigidity (fun i => (v i : ℂ)) (fun k => (t k : ℂ)) E := by
  intro A B d hE
  obtain ⟨a,b,c,hR⟩ := h (fun i => (A i).re) (fun i => (B i).re)
    (fun k => (d k).re) (by
      intro i j k he
      simpa [Complex.mul_re] using congrArg Complex.re (hE i j k he))
  obtain ⟨e,f,g,hI⟩ := h (fun i => (A i).im) (fun i => (B i).im)
    (fun k => (d k).im) (by
      intro i j k he
      simpa [Complex.mul_im] using congrArg Complex.im (hE i j k he))
  refine ⟨⟨a,e⟩,⟨b,f⟩,⟨c,g⟩,fun k => ?_⟩
  rw [← Complex.ofReal_pow]
  exact Complex.ext (by simpa [Complex.mul_re,-Complex.ofReal_pow] using hR k)
    (by simpa [Complex.mul_im,-Complex.ofReal_pow] using hI k)

variable {x y : J → K} {ρ : K →+* ℝ} {c p : ℝ}

theorem fixed_real_embedding {σ : K →+* ℝ} {d : J → ℝ} {Y Z : I → ℝ}
    (h : ProjectiveClock σ x y d) (h' : ProjectiveClock ρ x y t)
    (hgen : Subfield.closure (clockValues (clockRatio x y)) = ⊤)
    (hrig : ClockRigidity v t E)
    (hu : ∀ i j k, E i j k → u i-u j = (v i-v j)*t k)
    (hZ : ∀ i j k, E i j k → Z i-Z j = (Y i-Y j)*d k)
    {i j l : I} {r s m : J} (hr : E i j r) (hs : E j l s) (hm : E l i m)
    (hv : v i ≠ v j) (hrs : t r ≠ t s) (hrm : t r ≠ t m)
    (hpow : DistancePower v Y c p) (hc : 0 < c) (ht : CompactTrack v Y) :
    p = 1 ∧ σ = ρ := by
  obtain ⟨hp,A,B,hA,hY⟩ := hpow.affine hc ht
  exact ⟨hp,h.fixed_of_horizontal h' hgen hrig hu hZ hA hY hr hs hm hv hrs hrm⟩

theorem fixed_complex_embedding {σ : K →+* ℂ} {d : J → ℂ} {Y Z : I → ℂ}
    (h : ProjectiveClock σ x y d) (h' : ProjectiveClock ρ x y t)
    (hgen : Subfield.closure (clockValues (clockRatio x y)) = ⊤)
    (hrig : ClockRigidity v t E)
    (hu : ∀ i j k, E i j k → u i-u j = (v i-v j)*t k)
    (hZ : ∀ i j k, E i j k → Z i-Z j = (Y i-Y j)*d k)
    {i j l : I} {r s m : J} (hr : E i j r) (hs : E j l s) (hm : E l i m)
    (hv : v i ≠ v j) (hrs : t r ≠ t s) (hrm : t r ≠ t m)
    (hpow : DistancePower v Y c p) (hc : 0 < c) (ht : CompactTrack v Y) :
    p = 1 ∧ σ = Complex.ofRealHom.comp ρ := by
  obtain ⟨hp,A,B,hA,hY⟩ := hpow.affine hc ht
  have hu' (i j : I) (k : J) (he : E i j k) :
      (u i : ℂ)-u j = ((v i : ℂ)-v j)*t k := by
    exact_mod_cast hu i j k he
  simp only [Complex.real_smul] at hY
  exact ⟨hp,h.fixed_of_horizontal (h'.map Complex.ofRealHom) hgen
    (complex_clock_rigidity hrig) hu' hZ hA hY hr hs hm (Complex.ofReal_injective.ne hv)
    (Complex.ofReal_injective.ne hrs) (Complex.ofReal_injective.ne hrm)⟩

theorem fixed_real_pairs {σ : K →+* ℝ} {d : J → ℝ} {Y Z : I → ℝ}
    (h : ProjectiveClock σ x y d) (h' : ProjectiveClock ρ x y t)
    (hgen : Subfield.closure (clockValues (clockRatio x y)) = ⊤)
    (hrig : ClockRigidity v t E)
    (hu : ∀ i j k, E i j k → u i-u j = (v i-v j)*t k)
    (hZ : ∀ i j k, E i j k → Z i-Z j = (Y i-Y j)*d k)
    {i j l : I} {r s m : J} (hr : E i j r) (hs : E j l s) (hm : E l i m)
    (hv : v i ≠ v j) (hrs : t r ≠ t s) (hrm : t r ≠ t m)
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hpow : PairPower μ c p) (hc : 0 < c) (ha : AtomlessAxis μ)
    (hsupp : ∀ i, (v i,Y i) ∈ fullPoints μ) : p = 1 ∧ σ = ρ := by
  obtain ⟨hp,A,B,hA,hY⟩ := hpow.affine hc ha
  exact ⟨hp,h.fixed_of_horizontal h' hgen hrig hu hZ hA
    (B := B) (fun i => hY _ (hsupp i)) hr hs hm hv hrs hrm⟩

theorem fixed_complex_pairs {σ : K →+* ℂ} {d : J → ℂ} {Y Z : I → ℂ}
    (h : ProjectiveClock σ x y d) (h' : ProjectiveClock ρ x y t)
    (hgen : Subfield.closure (clockValues (clockRatio x y)) = ⊤)
    (hrig : ClockRigidity v t E)
    (hu : ∀ i j k, E i j k → u i-u j = (v i-v j)*t k)
    (hZ : ∀ i j k, E i j k → Z i-Z j = (Y i-Y j)*d k)
    {i j l : I} {r s m : J} (hr : E i j r) (hs : E j l s) (hm : E l i m)
    (hv : v i ≠ v j) (hrs : t r ≠ t s) (hrm : t r ≠ t m)
    {μ : Measure (ℝ × ℂ)} [IsProbabilityMeasure μ]
    (hpow : PairPower μ c p) (hc : 0 < c) (ha : AtomlessAxis μ)
    (hsupp : ∀ i, (v i,Y i) ∈ fullPoints μ) :
    p = 1 ∧ σ = Complex.ofRealHom.comp ρ := by
  obtain ⟨hp,A,B,hA,hY⟩ := hpow.affine hc ha
  have hu' (i j : I) (k : J) (he : E i j k) :
      (u i : ℂ)-u j = ((v i : ℂ)-v j)*t k := by
    exact_mod_cast hu i j k he
  have hY' (i : I) : Y i = (v i : ℂ)*A+B := by
    rw [← Complex.real_smul]
    exact hY _ (hsupp i)
  exact ⟨hp,h.fixed_of_horizontal (h'.map Complex.ofRealHom) hgen
    (complex_clock_rigidity hrig) hu' hZ hA hY' hr hs hm (Complex.ofReal_injective.ne hv)
    (Complex.ofReal_injective.ne hrs) (Complex.ofReal_injective.ne hrm)⟩

end Directions.BandGap.Lift
