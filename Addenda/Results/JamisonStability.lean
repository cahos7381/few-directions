module

public import Addenda.Counting.SpectrumReal

/-!
# Robust affine recovery with erasures, over the complex and the real plane
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Gauge Scale Spectrum
variable {ι : Type} {S : Finset ι} {x y z : ι → ℂ} {P D : Finset ℂ} {Z : ℂ → ℂ}

/-- The cost counts both orientations. The best affine fit is independent of all erasures. -/
theorem jamison_ratio_gap (h : Clean S x y) (z : ι → ℂ) :
    ∃ a b c, (∀ p q r, power S (off x y z a b c) ≤ power S (off x y z p q r)) ∧
      ∀ D g, 2*(3*(S.card:ℝ)-2*((dirs S x y).card:ℝ)-2*((D:Finset ℂ).card:ℝ))*
        power S (off x y z a b c) ≤ cost S x y z D g := by
  obtain ⟨u,v,hf⟩ := make_frame h.spanning
  obtain ⟨a,b,c,he⟩ := hf.affine_tail z
  exact ⟨a,b,c,nearest hf h.spanning.nonempty he,hf.least h he⟩

theorem jamison_retained_ratios (h : Clean S x y) (hz : retains S x y z D)
    (hs : 2*(dirs S x y).card+2*D.card < 3*S.card) :
    ∃ a b c, ∀ i∈S, z i = linear x y a b c i :=
  rigidity h hz hs

/-- The erased real directions are identified by their double-angle codes. -/
theorem jamison_real_ratios (h : General P) (hn : 2<P.card)
    (hz : keeps P Z D) (hs : 2*(lines P).card+2*D.card < 3*P.card) :
    ∃ a b c : ℂ, ∀ p∈P, Z p = a*p+b*conj p+c := by
  apply rigidity (conjugate_clean h hn) hz.complex
  rwa [conjugate_m,card_image_of_injective _ inv_injective]

theorem jamison_forget_direction (h : General P) (hn : 2<P.card)
    (hs : 2*(lines P).card+2 < 3*P.card) (d : ℂ)
    (hz : keeps P Z {d}) :
    ∃ a b c : ℂ, ∀ p∈P, Z p = a*p+b*conj p+c :=
  jamison_real_ratios h hn hz (by simpa using hs)

end Directions
