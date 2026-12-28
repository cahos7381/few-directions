module

public import Directions.Rigidity.Mantle27RowLimit

/-!
# A common limiting operator and its symmetric form
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f g w : X → ℝ} {S T : Set X} {z : ℕ → X → ℝ} {C : ℝ}
  {K : X → X → ℝ} {Q : ℕ → X → X → ℝ}
variable {𝒜 : Set (Set X)} {U : Set X → X → ℝ}
variable {R : (X → ℝ) → X → ℝ}

def Means (μ : Measure X) (C : ℝ) (𝒜 : Set (Set X)) (U : Set X → X → ℝ)
    (R : (X → ℝ) → X → ℝ) : Prop :=
  ∀ f, Fraction μ f → RowTarget μ C 𝒜 U f (R f)

def response (C : ℝ) (R : (X → ℝ) → X → ℝ) (f : X → ℝ) (x : X) := C * R f x

def rowPair (μ : Measure X) (C : ℝ) (R : (X → ℝ) → X → ℝ) (f g : X → ℝ) :=
  ∫ x, response C R f x * g x ∂μ

theorem RowLimits.means [IsSeparable μ] (h : RowLimits μ Q C 𝒜 U) :
    ∃ R, Means μ C 𝒜 U R := by
  choose! R hR using fun f (hf : Fraction μ f) => h.target hf
  exact ⟨R,hR⟩

omit [IsFiniteMeasure μ] in
theorem RowLimits.reindex (h : RowLimits μ Q C 𝒜 U) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    RowLimits μ (Q ∘ k) C 𝒜 U :=
  ⟨fun _ => h.terms _,h.dense,fun S hs => ⟨fun _ => (h.limit S hs).terms _,
    (h.limit S hs).limit,(h.limit S hs).convergence.comp hk⟩⟩

theorem RowLimits.pair (h : RowLimits μ Q C 𝒜 U) (hr : Means μ C 𝒜 U R)
    (hz : ∀ n, Fraction μ (z n)) (hf : Fraction μ f) (hg : Fraction μ g)
    (hw : WeakTests μ z f) :
    Tendsto (fun n => interact μ (Q n) (z n) g) atTop (𝓝 (rowPair μ C R f g)) := by
  have ht := (h.weak hz hw (hr _ hf) g hg.integrable).const_mul C
  have he : rowPair μ C R f g = C * ∫ x, g x * R f x ∂μ := by
    simp only [rowPair,response,mul_assoc,mul_comm (R f _) (g _),integral_const_mul]
  rw [he]
  apply ht.congr'
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [(h.terms n).scaled_pairing (hz n) hg,mul_div_cancel₀ _ (h.terms n).positive.ne']

theorem RowLimits.cross (h : RowLimits μ Q C 𝒜 U) (hr : Means μ C 𝒜 U R) :
    CrossTests μ Q (rowPair μ C R) :=
  fun _ hk _ _ _ hz hf hg hw => (h.reindex hk.tendsto_atTop).pair hr hz hf hg hw

theorem RowLimits.symmetric (h : RowLimits μ Q C 𝒜 U) (hr : Means μ C 𝒜 U R)
    (hf : Fraction μ f) (hg : Fraction μ g) :
    rowPair μ C R f g = rowPair μ C R g f := by
  have h₁ := h.pair hr (fun _ => hf) hf hg (fun _ _ => tendsto_const_nhds)
  have h₂ := h.pair hr (fun _ => hg) hg hf (fun _ _ => tendsto_const_nhds)
  exact tendsto_nhds_unique (h₁.congr (fun n => interact_comm (h.terms n).symmetric f g)) h₂

end Directions.Mantle
