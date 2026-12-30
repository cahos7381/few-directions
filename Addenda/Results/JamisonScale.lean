module

public import Addenda.Limits.ScaleRigid

/-!
# Bounded parallel ratios and uniqueness of their affine realizations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Scale Gauge Atlas
variable {ι : Type} [Fintype ι] {x y z u v : ι → ℂ} {o i j k l : ι}

theorem jamison_uniform_spacing (ι : Type) [Fintype ι] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j : ι, i≠j →
      ∀ x y : ι → ℂ, admissible x y → ε ≤ gap x y i j :=
  Scale.uniform ι

theorem jamison_ratio_bound (ι : Type) [Fintype ι] :
    ∃ B : ℝ, 0 < B ∧ ∀ x y : ι → ℂ, sample x y → ∀ i j k l, k≠l →
      ∀ t : ℂ, ratio x y i j k l t → ‖t‖ ≤ B :=
  bounded_ratios ι

theorem jamison_affine_lift (h : sample x y) (hz : obeys x y z) :
    ∃ a b c, z = Scale.linear x y a b c :=
  h.lift hz

theorem jamison_ratios_unique (h : sample x y)
    (ha : anchored x y o i j) (hb : anchored u v o i j)
    (hr : ∀ a b c d, c≠d → ∀ t, ratio x y a b c d t → ratio u v a b c d t) :
    x=u ∧ y=v := by
  have hu : obeys x y u := fun a b c d hn t he => (hr a b c d hn t he).1
  have hv : obeys x y v := fun a b c d hn t he => (hr a b c d hn t he).2
  have hn := ha.area.trans_ne one_ne_zero
  obtain ⟨hx,hy⟩ := coordinates_obey x y
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ha
  obtain ⟨g₁,g₂,g₃,g₄,g₅,g₆⟩ := hb
  exact ⟨h.agree hx hu hn (h₁.trans g₁.symm) (h₃.trans g₃.symm) (h₅.trans g₅.symm),
    h.agree hy hv hn (h₂.trans g₂.symm) (h₄.trans g₄.symm) (h₆.trans g₆.symm)⟩

end Directions
