module

public import Addenda.Configurations.EraseComplete

/-!
# Exact odd-order spectrum at the next direction threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Trace Trace.Triple Trace.Triple.Deletion Corners Trim
open scoped Classical

variable {P A : Finset ℂ} {n m h d : ℕ} {t u : ℂ}

/-- An exact single-vertex loss formula valid also for small polygons. -/
theorem direction_six_loss (hv : Twin.Valid h u) (hh : 8 ≤ h) (ht : t ∈ roots h) :
    count (puncture h u t) 6 + Deletion.loss h (scale (code u) t) = Triple.value h ∧
    Eligible h (scale (code u) t) := ⟨equation hv hh ht,possible (grid hv hh) ht⟩

/-- Every possible count already occurs with a fixed polygon and fixed poles. -/
theorem direction_six_family (hh : 180 < h) (hv : Twin.Valid h u) :
    (roots h).image (fun t => count (puncture h u t) 6) = Deletion.spectrum h :=
  all_models hh hv

/-- With an odd number of points there is one missing vertex and one
more possible direction threshold. -/
theorem direction_six_odd (hn : 55002 ≤ P.card) (ho : Odd P.card) (hg : General P)
    (hm : (lines P).card+4 ≤ 2*P.card) (hs : A ⊆ P) (hq : OnConic A)
    (hc : P.card = A.card+2) (he : ∀ X ⊆ P, OnConic X → X.card+2 ≤ P.card) :
    (lines P).card+4 = 2*P.card ∧ count P 6 ∈ Deletion.spectrum (P.card-1) ∧
    count P 5 + 6*count P 6 + (P.card-2).choose 5 = P.card.choose 5 := by
  exact ⟨(Deletion.forced he hg hs hq hc.le hn ho hm).1,
    (Deletion.complete hn ho).mp ⟨P,A,rfl,hg,hm,hs,hq,hc,he,rfl⟩,
    (interval he hg hs hq hc.le hn (by omega)).1⟩

/-- No regular-polygon hypothesis on the original sample is needed. -/
theorem direction_six_spectrum (hn : 55002 ≤ n) (ho : Odd n) :
    (∃ P A : Finset ℂ, P.card = n ∧ General P ∧ (lines P).card+4 ≤ 2*n ∧
      A ⊆ P ∧ OnConic A ∧ P.card = A.card+2 ∧
      (∀ X ⊆ P, OnConic X → X.card+2 ≤ P.card) ∧ count P 6 = m) ↔
        m ∈ Deletion.spectrum (n-1) := Deletion.complete hn ho

theorem direction_six_choices (hh : 180 < h) (hv : Even h) :
    (Deletion.spectrum h).card = number h ∧
    1 ≤ (Deletion.spectrum h).card ∧ (Deletion.spectrum h).card ≤ 6 ∧
    ((Deletion.spectrum h).card = 6 ↔ h%420 = 210) := by
  rw [count_spectrum hh hv]
  exact ⟨rfl,(number_range h).1,(number_range h).2,Deletion.six hv⟩

theorem direction_six_choices_period (hd : Even d) :
    (∃ n, ∀ h, n ≤ h → Even h →
      (Deletion.spectrum (h+d)).card = (Deletion.spectrum h).card) ↔ 2520 ∣ d :=
  least_spectrum hd

end Directions
