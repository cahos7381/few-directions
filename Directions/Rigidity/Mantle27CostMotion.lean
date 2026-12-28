module

public import Directions.Rigidity.Mantle27FixedMask

/-!
# Moving density masks under angular and ambient mass estimates
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {P : (X → ℝ) → (X → ℝ) → ℝ} {L C e : ℝ} {f g w v : X → ℝ} {A D S T : Set X}

open scoped symmDiff

omit [IsFiniteMeasure μ] in
theorem fraction_le_one (hf : Fraction μ f) : f ≤ᵐ[μ] (fun _ => 1) :=
  hf.valid.mono fun _ hx => hx.2

omit [MeasurableSpace X] in
theorem mark_le_of_subset (h : A ⊆ D) : mark A ≤ mark D :=
  fun x => by
    by_cases hx : x ∈ A
    · simp [mark,hx,h hx]
    by_cases hd : x ∈ D <;> simp [mark,hx,hd]

omit [MeasurableSpace X] in
theorem mark_diff_bound (A D : Set X) :
    (fun x => |mark A x-mark D x|) ≤ mark (A ∆ D) :=
  fun x => by
    by_cases ha : x ∈ A <;> by_cases hd : x ∈ D <;>
      simp [mark,ha,hd,mem_symmDiff]

theorem mark_mass (μ : Measure X) (hA : MeasurableSet A) :
    (∫ x, mark A x ∂μ) = μ.real A := by
  rw [mark,integral_indicator hA,setIntegral_const,smul_eq_mul,mul_one]

theorem mark_gap (hA : MeasurableSet A) (hD : MeasurableSet D) :
    (∫ x, |mark A x-mark D x| ∂μ) ≤ μ.real (A ∆ D) := by
  rw [← mark_mass μ (hA.symmDiff hD)]
  exact integral_mono_ae ((fraction_mark hA).absDiff (fraction_mark hD)).integrable
    (fraction_mark (hA.symmDiff hD)).integrable (ae_of_all _ (mark_diff_bound A D))

omit [IsFiniteMeasure μ] in
theorem AngularForm.mono_pair (h : AngularForm μ P L)
    (hf : Fraction μ f) (hg : Fraction μ g) (hw : Fraction μ w) (hv : Fraction μ v)
    (h₁ : f ≤ᵐ[μ] g) (h₂ : w ≤ᵐ[μ] v) : P f w ≤ P g v := by
  refine (h.mono hf hw hv h₂).trans ?_
  rw [h.symmetric _ _ hf hv,h.symmetric _ _ hg hv]
  exact h.mono hv hf hg h₁

omit [IsFiniteMeasure μ] in
theorem AngularForm.sparse (h : AngularForm μ P L)
    (hf : Fraction μ f) (hg : Fraction μ g) (hw : Fraction μ w)
    (hA : MeasurableSet A) (hm : (fun x => |f x-g x|) ≤ᵐ[μ] mark A) :
    |P f w-P g w| ≤ P (mark A) (fun _ => 1) :=
  (h.gapLeft hf hg hw).trans (h.mono_pair (hf.absDiff hg) (fraction_mark hA) hw
    (fraction_one _) hm (fraction_le_one hw))

omit [IsFiniteMeasure μ] in
theorem AngularForm.moveCost {a b c d : X → ℝ} {e₁ e₂ e₃ : ℝ}
    (h : AngularForm μ P L) (hf : Fraction μ f) (hg : Fraction μ g)
    (ha : Fraction μ a) (hc : Fraction μ c)
    (he : ∀ v, Fraction μ v → P (fun x => |g x-f x|) v ≤ e₁)
    (h₁ : P f a-P f b ≤ e₂) (h₂ : P f c-P f d ≤ e₃) :
    cutCost P g a c ≤ cutCost P f b d + (4*e₁+e₂+e₃) := by
  have hh := (abs_le.mp (h.cost_gap hf hg ha hc he)).2
  unfold cutCost at *
  linarith only [hh,h₁,h₂]

theorem AngularForm.budget_mono {S' T' : Set X} {r : ℝ}
    (h : AngularForm μ P L) (hr : 0 ≤ r)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hS' : MeasurableSet S') (hT' : MeasurableSet T') (hs : S ⊆ S') (ht : T ⊆ T') :
    cutBudget μ P L r S T ≤ cutBudget μ P L r S' T' := by
  have hp (A D : Set X) (ha : MeasurableSet A) (hd : MeasurableSet D) (hu : A ⊆ D) :
      P (mark A) (mark A) ≤ P (mark D) (mark D) :=
    h.mono_pair (fraction_mark ha) (fraction_mark hd) (fraction_mark ha) (fraction_mark hd)
      (ae_of_all _ (mark_le_of_subset hu)) (ae_of_all _ (mark_le_of_subset hu))
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (measureReal_mono (union_subset_union hs ht)) hr) h.nonneg)
      (mul_le_mul_of_nonneg_left (add_le_add (hp _ _ hS hS' hs) (hp _ _ hT hT' ht)) (by norm_num))

end Directions.Mantle
