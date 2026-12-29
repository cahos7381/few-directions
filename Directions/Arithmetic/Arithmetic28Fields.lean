module

public import Directions.Arithmetic.Arithmetic28FieldLower

/-!
# Exact minima on conics and in convex position over any real number field

The upper bound has K-coordinates on an ellipse. The lower bound allows
one unrestricted affine change of frame followed by K-valued slopes.
The formula for the saving is periodic from the outset.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical

namespace Directions

open Arithmetic Literal
variable {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K] {P A V : Finset ℂ}
  {h n C : ℕ}

namespace Arithmetic

theorem field_attain (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (hn : 3≤n) :
    ∃ P, FieldSample K P n ∧ (lines P).card+best K n = 2*n := by
  obtain ⟨P,hp,hm⟩ := field_example K hn
  have ht := ellipse_bound (of_coordinates hp.1) hp.2.2.1 (by rw [hp.2.2.2.2];exact hn)
  rw [hp.2.2.2.2] at ht
  exact ⟨P,hp,le_antisymm hm ht⟩

theorem best_ge_saving (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (hn : 3≤n) :
    saving n ≤ best K n := by
  obtain ⟨P,hp,hm⟩ := attain hn
  have ht := ellipse_bound (of_coordinates (hp.field K).1) hp.2.2.1 (by rw [hp.2.2.2.2];exact hn)
  rw [hp.2.2.2.2] at ht
  have hs : saving n ≤ 6 := by unfold saving;split_ifs <;> omega
  unfold Arithmetic.minimum at hm
  omega

theorem best_rational (hn : 3≤n) :
    best (⊥ : IntermediateField ℚ ℝ) n = saving n := by
  obtain ⟨P,hp,hm⟩ := field_example (⊥ : IntermediateField ℚ ℝ) hn
  have ht := rational_ellipse_min (of_coordinates hp.1) hp.2.2.1 (by rw [hp.2.2.2.2];exact hn)
  rw [hp.2.2.2.2] at ht
  unfold Arithmetic.minimum at ht
  exact le_antisymm (by omega) (best_ge_saving _ hn)

/-- The best uniform saving for this field. It is achieved precisely at multiples
of the largest admissible order. -/
def periodBound (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] : ℕ :=
  ((range (capacity (Module.finrank ℚ K)+1)).filter (Admissible K)).sup id

theorem Admissible.le_periodBound (ha : Admissible K h) : h≤periodBound K :=
  le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha.bound),ha⟩)

theorem periodBound_admissible (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] :
    Admissible K (periodBound K) := by
  have hn : ((range (capacity (Module.finrank ℚ K)+1)).filter (Admissible K)).Nonempty :=
    ⟨6,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (six_admissible K).bound),six_admissible K⟩⟩
  obtain ⟨h,hh,he⟩ := Finset.sup_mem_of_nonempty (f:=id) hn
  unfold periodBound
  rw [←he]
  exact (mem_filter.mp hh).2

theorem best_le_periodBound (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (n : ℕ) :
    best K n ≤ periodBound K := by
  have := (six_admissible K).le_periodBound
  rcases best_possible K n with e|⟨e,_⟩|⟨h,hh,⟨_,hr⟩|⟨e,_⟩⟩
  · omega
  · omega
  · exact hr.1.trans hh.le_periodBound
  omega

theorem best_iff_dvd (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (n : ℕ) :
    best K n = periodBound K ↔ periodBound K∣n := by
  have hb := (six_admissible K).le_periodBound
  constructor
  · intro he
    have hs := best_possible K n
    rw [he] at hs
    rcases hs with e|⟨e,_⟩|⟨h,hh,⟨_,hr⟩|⟨e,_⟩⟩
    · omega
    · omega
    · have hh' := le_antisymm hh.le_periodBound hr.1
      have hd := hr.2
      rw [hh',Nat.add_sub_cancel] at hd
      exact (mul_dvd_mul_iff_left (by decide : (2:ℕ)≠0)).mp hd
    omega
  intro hd
  apply le_antisymm (best_le_periodBound ..)
  apply Possible.le_best
  exact .inr (.inr ⟨_,periodBound_admissible K,.inl
    ⟨by omega,le_rfl,by rw [Nat.add_sub_cancel];exact mul_dvd_mul_left _ hd⟩⟩)

theorem field_min (hp : Over K P) (hg : General P) (hn : 275≤P.card)
    (hk : 2*capacity (Module.finrank ℚ K)+1 < P.card)
    (ha : (lines P).card ≤ 2*P.card → ∃ F : PlaneMap, Alternatives (P.image F)) :
    fieldMinimum K P.card ≤ (lines P).card := by
  unfold fieldMinimum
  suffices h : 2*P.card≤(lines P).card+best K P.card by omega
  apply field_arithmetic (by omega) (Jet.lower hg (by omega))
  · intro hm
    exact ellipse_bound hp (hp.only_ellipse hg (by omega) hk hm (ha (by omega))) (by omega)
  intro _ ho hm
  obtain ⟨F,hF⟩ := ha (by omega)
  have hc := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  rcases hF with hd|hr|hh|⟨p,h,hu⟩
  · have he : EllipseOrCentre P := ⟨F,fun _ hx => hd _ (mem_image_of_mem F hx)⟩
    rcases he.cases with he|⟨p,hp',he⟩
    · exact ellipse_bound hp he (by omega)
    obtain ⟨h5,G,f,_,hpnt,hG⟩ := centred_four_odd hg hp' he hn hm ho
    have hs : ∀ c∈roots P.card, c*1∈codes (P.image G) := by
      intro c hc
      rw [mul_one,hG,hpnt.codes_eq ho h5 (by omega)]
      exact mem_union_left _ hc
    have := le_capacity Module.finrank_pos (hp.orbit G (by omega) hs)
    omega
  · have ht := para_lower hr
    rw [←card_lines] at ht
    omega
  · have ht := hyperbola_even (hg.image_affine F) (by omega) (by omega) hh
    rw [hc] at ht
    exact (Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr ht)).elim
  have := hp.outlying F hu
  omega

end Arithmetic

/-- For n at least three, the exact minimum among K-points in general position on a conic. -/
theorem jamison_field_conic_minimum (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K]
    (hn : 3≤n) :
    IsLeast {m : ℕ | ∃ P : Finset ℂ, P.card=n ∧ (∀ x∈P, PointOver K x) ∧
      NoThreeCollinear P ∧ OnConic P ∧ (slopes P).card=m} (fieldMinimum K n) := by
  constructor
  · obtain ⟨P,⟨hp,hg,he,_,hc⟩,hm⟩ := field_attain K hn
    refine ⟨P,hc,hp,no_three_iff.mpr hg,he.onConic,?_⟩
    rw [card_slopes,fieldMinimum]
    omega
  rintro _ ⟨P,rfl,hp,hg,he,rfl⟩
  have := conic_bound (of_coordinates hp) (no_three_iff.mp hg) he hn
  rw [card_slopes,fieldMinimum]
  omega

theorem jamison_field_convex_min (hp : Over K P) (hg : General P)
    (hc : 0<C) (hn : sevenThreshold C ≤ P.card)
    (hk : 2*capacity (Module.finrank ℚ K)+1 < P.card)
    (hs : V⊆P) (hv : ∀ x∈V, Vertex V x) (ha : P.card ≤ C*V.card+1) :
    fieldMinimum K P.card ≤ (lines P).card :=
  field_min hp hg (by have := threshold_base hc;omega) hk
    (fun hm => Views.improved hc hn hg hm hs hv ha)

theorem jamison_field_conic_subset_min (hp : Over K P) (hg : General P)
    (hc : 0<C) (hn : sevenThreshold (2*C) ≤ P.card)
    (hk : 2*capacity (Module.finrank ℚ K)+1 < P.card)
    (hs : A⊆P) (he : OnConic A) (ha : P.card≤C*A.card) :
    fieldMinimum K P.card ≤ (lines P).card :=
  field_min hp hg (by have := threshold_base (by omega : 0<2*C);omega) hk
    (conic_alternatives hg hc hn hs he ha)

theorem jamison_field_near_min (hp : Over K P) (hg : General P)
    (hn : 55002≤P.card) (hk : 2*capacity (Module.finrank ℚ K)+1 < P.card)
    (hs : A⊆P) (he : OnConic A) (ha : P.card ≤ A.card+2) :
    fieldMinimum K P.card ≤ (lines P).card :=
  field_min hp hg (by omega) hk
    (fun hm => Corners.alternatives_of_large_conic hg hs he (by omega) (by omega))

theorem jamison_field_convex_minimum (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K]
    (hn : 60000000000000≤n) (hk : 2*capacity (Module.finrank ℚ K)+1 < n) :
    IsLeast {m : ℕ | ∃ P : Finset ℂ, P.card=n ∧ (∀ x∈P, PointOver K x) ∧
      NoThreeCollinear P ∧ (∀ x∈P, Vertex P x) ∧ (slopes P).card=m} (fieldMinimum K n) := by
  constructor
  · obtain ⟨P,⟨hp,hg,_,hv,hc⟩,hm⟩ := field_attain K (by omega : 3≤n)
    refine ⟨P,hc,hp,no_three_iff.mpr hg,hv,?_⟩
    rw [card_slopes,fieldMinimum]
    omega
  rintro _ ⟨P,rfl,hp,hg,hv,rfl⟩
  rw [card_slopes]
  exact jamison_field_convex_min (of_coordinates hp) (no_three_iff.mp hg) (by decide : 0<1)
    (by rwa [seven_explicit]) hk (Subset.refl _) hv (by omega)

end Directions
