module

public import Directions.Arithmetic.Arithmetic28Residues
public import Directions.NearMinimum.OddFour

/-!
# Exact integer minima for the conic and convex-subset theorems

The lower bound needs only rational slopes in some affine chart. For
each size the upper bound has integer coordinates, is in convex position
and lies on one ellipse. All counts include the possible vertical direction.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical

namespace Directions

open Literal Arithmetic
variable {P V A : Finset ℂ} {C n : ℕ}

namespace Arithmetic

theorem hyperbola_even (hg : General P) (hn : 6≤P.card)
    (hm : (lines P).card+4=2*P.card) (hh : ∀ x∈P, x=0 ∨ Hyp x) :
    2∣P.card := by
  rw [card_lines] at hm
  by_cases hz : 0∈P
  · have hc := card_erase_of_mem hz
    have ht : ∀ x ∈ P.erase 0, Hyp x :=
      fun x hx => (hh x (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
    have := hyperbola_with_centre hg hz (erase_subset ..) ht (by omega)
    omega
  exact even_iff_two_dvd.mp ((hyper_extremal
    (fun t ht => (hh _ ht).resolve_left (fun he => hz (he ▸ ht)))).2 hm.le).1

theorem rational_four (hp : RationalFrame P) (hg : General P)
    (hn : 275≤P.card) (hm : (lines P).card+4=2*P.card)
    (ha : ∃ F : PlaneMap, Alternatives (P.image F)) :
    2∣P.card ∨ 6∣(P.card+1) := by
  by_cases hv : 2∣P.card
  · exact .inl hv
  have ho : Odd P.card := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hv)
  obtain ⟨F,hF⟩ := ha
  have hc := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  rcases hF with hd|hr|hh|⟨p,h,hu⟩
  · have he : EllipseOrCentre P := ⟨F,fun _ hx => hd _ (mem_image_of_mem F hx)⟩
    rcases he.cases with he|⟨p,hp',he⟩
    · exact ellipse_four hp he (by omega) hm
    obtain ⟨h5,G,f,_,hpnt,hG⟩ := centred_four_odd hg hp' he hn hm ho
    have hs : ∀ c∈roots P.card, c*1∈codes (P.image G) := by
      intro c hc
      rw [mul_one,hG,hpnt.codes_eq ho h5 (by omega)]
      exact mem_union_left _ hc
    have ht := hp.orbit G (by omega) hs
    rw [IntermediateField.finrank_bot] at ht
    have := (le_capacity (by decide : 0<1) ht).trans_eq capacity_one
    omega
  · have ht := para_lower hr
    rw [←card_lines] at ht
    omega
  · exact .inl (by rw [←hc];exact hyperbola_even (hg.image_affine F) (by omega) (by omega) hh)
  have ht := hp.outlying F hu
  rw [IntermediateField.finrank_bot,capacity_one] at ht
  omega

theorem rational_min (hp : RationalFrame P) (hg : General P) (hn : 275≤P.card)
    (ha : (lines P).card ≤ 2*P.card → ∃ F : PlaneMap, Alternatives (P.image F)) :
    Arithmetic.minimum P.card ≤ (lines P).card := by
  apply minimum_le
  · intro hm
    rcases rational_alternatives hp hg (by omega) ha with e|⟨hd,hc,_⟩
    · omega
    exact ⟨hd,hc⟩
  exact fun hm => rational_four hp hg hn hm (ha (by omega))

theorem conic_min (hp : RationalFrame P) (hg : General P) (hn : 3≤P.card)
    (he : OnConic P) : Arithmetic.minimum P.card ≤ (lines P).card := by
  by_cases hs : P.card<6
  · have := (rational_conic hp hg he).not_six (by omega)
    have := Jet.lower hg hn
    unfold Arithmetic.minimum saving
    split_ifs <;> omega
  rcases NormalConic.of_onConic hg (by omega) he with h|⟨F,h⟩
  · exact rational_ellipse_min hp h hn
  apply minimum_le
  · intro hm
    rcases rational_conic hp hg he with e|⟨hd,hc,_⟩
    · omega
    exact ⟨hd,hc⟩
  intro hm
  have hc := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  rcases h with h|h
  · have ht : ∀ x∈P.image F, Par x := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact h _ hy
    have := para_lower ht
    rw [←card_lines] at this
    omega
  left
  rw [←hc]
  apply hyperbola_even (hg.image_affine F) (by omega) (by omega)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact .inr (h _ hy)

theorem attain (hn : 3≤n) :
    ∃ P, SampleSet P n ∧ (lines P).card = Arithmetic.minimum n := by
  obtain ⟨P,hp,hm⟩ := Hex.examples hn
  have ht := rational_ellipse_min hp.1.over hp.2.2.1 (by rw [hp.2.2.2.2];exact hn)
  rw [hp.2.2.2.2] at ht
  exact ⟨P,hp,le_antisymm hm ht⟩

end Arithmetic

theorem jamison_rational_convex_min (hp : RationalFrame P) (hg : General P)
    (hc : 0<C) (hn : sevenThreshold C ≤ P.card)
    (hs : V⊆P) (hv : ∀ x∈V, Vertex V x) (ha : P.card ≤ C*V.card+1) :
    Arithmetic.minimum P.card ≤ (lines P).card :=
  rational_min hp hg (by have := threshold_base hc;omega)
    (fun hm => Views.improved hc hn hg hm hs hv ha)

theorem jamison_rational_conic_min (hp : RationalFrame P) (hg : General P)
    (hc : 0<C) (hn : sevenThreshold (2*C) ≤ P.card)
    (hs : A⊆P) (he : OnConic A) (ha : P.card ≤ C*A.card) :
    Arithmetic.minimum P.card ≤ (lines P).card :=
  rational_min hp hg (by have := threshold_base (by omega : 0<2*C);omega)
    (conic_alternatives hg hc hn hs he ha)

theorem jamison_rational_near_min (hp : RationalFrame P) (hg : General P)
    (hn : 55002≤P.card) (hs : A⊆P) (he : OnConic A) (ha : P.card ≤ A.card+2) :
    Arithmetic.minimum P.card ≤ (lines P).card :=
  rational_min hp hg (by omega)
    (fun hm => Corners.alternatives_of_large_conic hg hs he (by omega) (by omega))

theorem jamison_rational_convex_power_min (hp : RationalFrame P) (hg : General P)
    (hn : 0<P.card) (hs : V⊆P) (hv : ∀ x∈V, Vertex V x)
    (ha : 10^15*P.card^3 ≤ V.card^4) :
    Arithmetic.minimum P.card ≤ (lines P).card := by
  obtain ⟨_,hc,ht,hl⟩ := convex_power (card_le_card hs) hn ha
  exact jamison_rational_convex_min hp hg hc ht hs hv (by omega)

/-- The least possible number for integral points on any conic is already attained
by integral points on an ellipse. There is no asymptotic qualifier. -/
theorem jamison_lattice_conic_minimum (hn : 3≤n) :
    IsLeast {m : ℕ | ∃ P : Finset ℂ, P.card = n ∧ IntegerPoints P ∧
      NoThreeCollinear P ∧ OnConic P ∧ (slopes P).card = m} (Arithmetic.minimum n) := by
  constructor
  · obtain ⟨P,⟨hi,hg,he,_,hc⟩,hm⟩ := attain hn
    exact ⟨P,hc,hi,no_three_iff.mpr hg,he.onConic,(card_slopes P).trans hm⟩
  rintro _ ⟨P,rfl,hi,hg,he,rfl⟩
  rw [card_slopes]
  exact conic_min hi.over (no_three_iff.mp hg) hn he

theorem jamison_lattice_convex_minimum (hn : 60000000000000≤n) :
    IsLeast {m : ℕ | ∃ P : Finset ℂ, P.card = n ∧ IntegerPoints P ∧
      NoThreeCollinear P ∧ (∀ x ∈ P, Vertex P x) ∧ (slopes P).card = m} (Arithmetic.minimum n) := by
  constructor
  · obtain ⟨P,⟨hi,hg,_,hv,hc⟩,hm⟩ := attain (by omega : 3≤n)
    exact ⟨P,hc,hi,no_three_iff.mpr hg,hv,(card_slopes P).trans hm⟩
  rintro _ ⟨P,rfl,hi,hg,hv,rfl⟩
  rw [card_slopes]
  exact jamison_rational_convex_min hi.over (no_three_iff.mp hg) (by decide : 0<1)
    (by rwa [seven_explicit]) (Subset.refl _) hv (by omega)

end Directions
