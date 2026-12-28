module

public import Directions.Margin.MannCover

/-!
# Cyclotomic relations over rational and arbitrary complex coefficients
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical

/-- The rational-coefficient short relation theorem. -/
theorem jamison_mann {ι : Type*} {S : Finset ι} {f : ι → ℂ} {h : ℕ}
    (hh : 0<h) (hf : ∀ i ∈ S, f i ∈ roots h)
    (a : ι → ℚ) (hz : ∑ i ∈ S, (a i:ℂ)*f i = 0)
    (hmin : ∀ T ⊆ S, T.Nonempty → (∑ i ∈ T, (a i:ℂ)*f i) = 0 → T=S)
    {i j : ι} (hi : i∈S) (hj : j∈S) :
    (f i / f j)^primorial S.card = 1 :=
  Mann.ratio hh hf a hz hmin hi hj

/-- For a fixed nonzero coefficient, one out of a bounded list of quotients
occurs in every torsion solution. The list works for the entire finite family. -/
theorem jamison_quotient_cover {ι α : Type*} [Fintype α] {S : Finset ι}
    {F : ι → α → ℂ} {c : α → ℂ} {d : α} {h : ℕ} (hh : 0<h)
    (hf : ∀ i ∈ S, ∀ e, F i e ∈ roots h)
    (hz : ∀ i ∈ S, ∑ e, c e * F i e = 0) (hd : c d ≠ 0) :
    ∃ U : Finset ℂ, U.card ≤ Mann.capacity (Fintype.card α) ∧
      ∀ i ∈ S, ∃ e ≠ d, F i d / F i e ∈ U :=
  Mann.cover hh hf hz hd

end Directions
