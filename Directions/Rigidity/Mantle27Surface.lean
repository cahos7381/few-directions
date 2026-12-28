module

public import Directions.Rigidity.Mantle27Cap

/-!
# A quadratic objective with two background masks
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {A D f g w : X → ℝ} {b : ℝ} {z : ℕ → X → ℝ}
  {K J Q : X → X → ℝ}

structure Surface (μ : Measure X) (K : X → X → ℝ) (A D w : X → ℝ) : Prop where
  kernel : Integrable (Function.uncurry K) (μ.prod μ)
  symmetry : ∀ x y, K x y = K y x
  active : Fraction μ A
  retained : Fraction μ D
  field : Integrable w μ

def heightAt (μ : Measure X) (K : X → X → ℝ) (A D w f : X → ℝ) :=
  interact μ K f f - interact μ K f A - interact μ K f D + ∫ x, w x*f x ∂μ

def tangentAt (μ : Measure X) (K : X → X → ℝ) (A D w f g : X → ℝ) :=
  2*interact μ K g f - interact μ K f f - interact μ K g A -
    interact μ K g D + ∫ x, w x*g x ∂μ

def CondNegative (μ : Measure X) (K : X → X → ℝ) : Prop :=
  ∀ d : X → ℝ, Box μ d → (∫ x, d x ∂μ) = 0 → interact μ K d d ≤ 0

theorem Surface.continuous (hs : Surface μ K A D w) (hw : WeakTests μ z f)
    (hz : ∀ n, Box μ (z n)) (hf : Box μ f) :
    Tendsto (fun n => heightAt μ K A D w (z n)) atTop (𝓝 (heightAt μ K A D w f)) := by
  have hl (g : X → ℝ) (hg : Box μ g) :
      Tendsto (fun n => interact μ K (z n) g) atTop (𝓝 (interact μ K f g)) := by
    simp_rw [interact_eq_potential hs.kernel hf hg,
      interact_eq_potential hs.kernel (hz _) hg]
    exact hw _ (integrable_potential hs.kernel hg)
  exact (((hw.energy hz hf hs.kernel).sub (hl _ hs.active.box)).sub
    (hl _ hs.retained.box)).add (hw _ hs.field)

omit [IsFiniteMeasure μ] in
theorem interact_line (hi : Integrable (Function.uncurry K) (μ.prod μ))
    (hf : Box μ f) (hg : Box μ g) {p : X → ℝ} (hp : Box μ p) (t : ℝ) :
    interact μ K (fun x => f x+t*g x) p =
      interact μ K f p + t*interact μ K g p := by
  have he : pair K (fun x => f x+t*g x) p =
      (fun a => pair K f p a + t*pair K g p a) := by
    ext
    unfold pair
    ring
  rw [interact,he,integral_add (integrable_pair hi hf hp)
    ((integrable_pair hi hg hp).const_mul t),integral_const_mul]
  rfl

omit [IsFiniteMeasure μ] in
theorem field_line (hi : Integrable w μ) (hf : Box μ f) (hg : Box μ g) (t : ℝ) :
    (∫ x, w x*(f x+t*g x) ∂μ) = (∫ x, w x*f x ∂μ)+t*∫ x, w x*g x ∂μ := by
  have he : (fun x => w x*(f x+t*g x)) = (fun x => w x*f x+t*(w x*g x)) := by
    ext
    ring
  rw [he,integral_add (hf.integrable_prod hi) ((hg.integrable_prod hi).const_mul t),
    integral_const_mul]

theorem Surface.expand (hs : Surface μ K A D w) (hf : Fraction μ f) (hg : Fraction μ g)
    (t : ℝ) :
    heightAt μ K A D w (fun x => f x+t*(g x-f x)) =
      heightAt μ K A D w f + t*(tangentAt μ K A D w f g-heightAt μ K A D w f) +
      t^2 * interact μ K (fun x => g x-f x) (fun x => g x-f x) := by
  have hd := hf.diff hg
  have he : (fun x => f x + 1*(g x-f x)) = g := by ext; ring
  have h₁ := interact_line hs.kernel hf.box hd hf.box 1
  have h₂ := interact_line hs.kernel hf.box hd hs.active.box 1
  have h₃ := interact_line hs.kernel hf.box hd hs.retained.box 1
  have h₄ := field_line hs.field hf.box hd 1
  rw [he] at h₁ h₂ h₃
  simp only [one_mul,add_sub_cancel] at h₄
  unfold heightAt tangentAt
  rw [interact_diagonal hs.kernel hf.box hd t,interact_comm hs.symmetry f
      (fun x => g x-f x),interact_line hs.kernel hf.box hd hs.active.box,
    interact_line hs.kernel hf.box hd hs.retained.box,field_line hs.field hf.box hd,
    h₁,h₂,h₃,h₄]
  ring

end Directions.Mantle
