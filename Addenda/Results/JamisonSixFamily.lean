module

public import Addenda.Incidence.SextRatio
public import Addenda.Results.JamisonEndpoint

/-!
# The exact initial size for finiteness at the even endpoint
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
variable {t : ℝ}

theorem jamison_six_eight (ht : 0<t) (hu : t<1) :
    (Sext.family t).card=6 ∧ General (Sext.family t) ∧ (lines (Sext.family t)).card=8 :=
  ⟨Sext.six ht,Sext.general ht hu,Sext.eight ht hu⟩

theorem jamison_six_infinite :
    {C : Set (Finset ℂ) | ∃ P : Finset ℂ, P.card=6 ∧ General P ∧
      (lines P).card=8 ∧ affineClass P=C}.Infinite :=
  Sext.classes

theorem jamison_endpoint_cutoff (N : ℕ) :
    (∀ n : ℕ, N≤n →
      {C : Set (Finset ℂ) | ∃ P : Finset ℂ, P.card=n ∧ General P ∧
        2*(lines P).card+2≤3*n ∧ affineClass P=C}.Finite) ↔ 7≤N := by
  constructor
  · intro h
    by_contra! ht
    apply jamison_six_infinite
    apply (h 6 (by omega)).subset
    rintro C ⟨P,hp,hg,hc,hf⟩
    exact ⟨P,hp,hg,by omega,hf⟩
  exact fun h _ hn => jamison_endpoint_real (h.trans hn)

end Directions
