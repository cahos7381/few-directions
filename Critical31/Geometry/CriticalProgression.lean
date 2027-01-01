/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalOpposite

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Commuting maps put the initial points in an arithmetic progression. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

namespace Chart

variable (C : Chart)

def X (i : ℕ) := C.b i * C.h i

def l := C.h 1 - 1

theorem xpos (hr : 1 < C.r) : 0 < C.X 1 :=
  mul_pos (C.bpos (by decide) hr) (C.hpos hr)

theorem support (hr : 1 < C.r) (hi : i < C.r) (hs : i < 5) :
    C.X 1 * C.h i = C.X 1 + C.l * C.X i := by
  have hh := C.pull_up hr hi (C.early hr hi hs)
  have hk := C.pull_up hr hr (C.early hr hr (by decide))
  obtain ⟨x,_,he⟩ := commute_at C.large (hh.relax (by omega)) (hk.relax (by decide))
  have hp := C.hpos hi
  have hp' := C.hpos hr
  unfold pull at he
  field_simp at he
  unfold X l
  linarith

theorem X_ne (hr : 1 < C.r) (hij : i < j) (hj : j < C.r) (hs : j < 5) : C.X i ≠ C.X j := by
  intro h
  have he : C.h i = C.h j := by
    apply mul_left_cancel₀ (C.xpos hr).ne'
    rw [C.support hr (hij.trans hj) (hij.trans hs),C.support hr hj hs,h]
  unfold X at h
  rw [he] at h
  exact (C.strict _ _ hij hj).ne (mul_right_cancel₀ (C.hpos hj).ne' h)

theorem mix_injective {m : ℕ} (hr : 1 < C.r)
    (hi : i < C.r) (hj : j < C.r) (hk : k < C.r) (hm : m < C.r)
    (si : i < 5) (sj : j < 5) (sk : k < 5) (sm : m < 5)
    (he : mix (C.b i) (C.h i) (C.b j) (C.h j) =
      mix (C.b k) (C.h k) (C.b m) (C.h m)) :
    C.X i + C.X j = C.X k + C.X m := by
  change (C.X i + C.X j)/(C.h i + C.h j) = (C.X k + C.X m)/(C.h k + C.h m) at he
  rw [div_eq_div_iff (add_pos (C.hpos hi) (C.hpos hj)).ne'
    (add_pos (C.hpos hk) (C.hpos hm)).ne'] at he
  apply mul_left_cancel₀ (C.xpos hr).ne'
  linear_combination (C.X 1 / 2)*he - ((C.X i + C.X j)/2) * (C.support hr hk sk) -
    ((C.X i + C.X j)/2) * (C.support hr hm sm) + ((C.X k + C.X m)/2) * (C.support hr hi si)
    + ((C.X k + C.X m)/2) * (C.support hr hj sj)

theorem midpoint (hr : 1 < C.r) (hi : i+2 < C.r) (hs : i+2 < 5) :
    C.X i + C.X (i+2) = C.X (i+1) + C.X (i+1) := by
  have h₁ : i < C.r := by omega
  have h₂ : i+1 < C.r := by omega
  have s₁ : i < 5 := by omega
  have s₂ : i+1 < 5 := by omega
  have ht := C.early hr hi hs
  have hz := C.mix_hit hr h₁ hi (C.thin_mono ht (by omega))
  have hv := mix_lt (C.strict _ _ (show i < i+2 by omega) hi) (C.hpos h₁) (C.hpos hi)
  rcases lt_trichotomy (mix (C.b i) (C.h i) (C.b (i+2)) (C.h (i+2))) (C.b (i+1)) with hl|he|hu
  · have hh := C.mix_only hr h₂ (C.thin_mono ht (by omega)) hz hv.1 hl
    have hg := C.mix_injective hr h₁ hi h₁ h₂ s₁ hs s₁ s₂ hh
    exact ((C.X_ne hr (by omega : i+1 < i+2) hi hs) (add_left_cancel hg).symm).elim
  · apply C.mix_injective hr h₁ hi h₂ h₂ s₁ hs s₂ s₂
    rw [he]
    unfold mix
    rw [eq_div_iff (add_pos (C.hpos h₂) (C.hpos h₂)).ne',mul_add]
  have hh := C.mix_only (i:=i+1) hr hi ht hz hu hv.2
  have hg := C.mix_injective hr h₁ hi h₂ hi s₁ hs s₂ hs hh
  exact ((C.X_ne hr (by omega : i < i+1) h₂ s₂) (add_right_cancel hg)).elim

theorem x_pattern (hr : 1 < C.r) (hi : i < C.r) (hs : i < 5) :
    C.X i = i * C.X 1 := by
  induction i using Nat.twoStepInduction with
  | zero => simp [X,C.base]
  | one => simp
  | more i h₁ h₂ =>
    have he := C.midpoint hr hi hs
    rw [h₁ (by omega) (by omega),h₂ (by omega) (by omega)] at he
    push_cast at he ⊢
    linarith

theorem h_pattern (hr : 1 < C.r) (hi : i < C.r) (hs : i < 5) :
    C.h i = 1 + i*C.l := by
  apply mul_left_cancel₀ (C.xpos hr).ne'
  rw [C.support hr hi hs,C.x_pattern hr hi hs]
  ring

theorem b_pattern (hr : 1 < C.r) (hi : i < C.r) (hs : i < 5) :
    C.b i = i * C.X 1 / (1 + i*C.l) := by
  rw [←C.h_pattern hr hi hs,eq_div_iff (C.hpos hi).ne']
  exact C.x_pattern hr hi hs

end Chart

end Directions.Critical
