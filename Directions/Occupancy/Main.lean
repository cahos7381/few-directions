module

public import Directions.Occupancy.SevenQuarters

/-!
# One interior point: classification, minimum and direction spectrum

The thresholds are finite natural numbers. They are specified only for
reproducibility, and are far too large to predict the first valid n.
No theorem in this file assumes that the vertices lie on a conic.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

/-- At least one in C points is required to be a vertex. -/
def vertexThreshold (C : ℕ) : ℕ :=
  max (chainThreshold C) (coreThreshold (coreCost C))

/-- A sufficient threshold for the single-interior-point theorem. -/
def threshold : ℕ := max 100 (4 * loss 1)

/-- The possible counts among n-point sets with n-1 hull vertices. -/
def spectrum (n : ℕ) : Set ℕ :=
  {m | ∃ (P : Finset ℂ) (p : ℂ), P.card = n ∧ General P ∧ SingleInterior P p ∧
    (lines P).card = m}

variable {P V : Finset ℂ} {p : ℂ} {C h n m : ℕ}

theorem threshold_ge : 100 ≤ threshold := le_max_left ..

theorem structure_of_vertices (hc : 0 < C) (hn : vertexThreshold C ≤ P.card)
    (hg : General P) (hm : 5 * (lines P).card ≤ 8 * P.card)
    (hv : ∀ x ∈ V, Vertex P x) (ha : P.card ≤ C * V.card) :
    ∃ T ⊆ P, OnEllipse T ∧ circleThreshold ≤ T.card ∧ 50 * (lines P).card ≤ 81 * T.card := by
  obtain ⟨hchain, hcore⟩ := max_le_iff.mp hn
  obtain ⟨S, hs, he, hl⟩ := conic_core hc hchain hg (by omega) hv ha
  have hE := ellipse_of_conic_core (coreCost_pos hc) hcore hg hm hs he hl
  exact many_on_ellipse (coreCost_pos hc) hcore hg hm hs hE hl

/-- Every non-vertex must be the centre of an ellipse through all other points. -/
theorem centre_of_nonvertex (hc : 0 < C) (hn : vertexThreshold C ≤ P.card)
    (hg : General P) (hm : 5 * (lines P).card ≤ 8 * P.card)
    (hv : ∀ x ∈ V, Vertex P x) (ha : P.card ≤ C * V.card)
    (hp : p ∈ P) (hnot : ¬Vertex P p) : CentredEllipse P p := by
  obtain ⟨T, ht, he, hsize, hd⟩ := structure_of_vertices hc hn hg hm hv ha
  exact force_centred_ellipse hg hp hnot ht he hsize hd

/-- At the endpoint four full polygons may occur as well. -/
theorem classification_closed (hn : threshold ≤ P.card) (hg : General P)
    (hi : SingleInterior P p) (hm : 4 * (lines P).card ≤ 7 * (P.card-1)) :
    (∃ h, InModel P p h) ∨ (∃ h, InFour P p h) := by
  obtain ⟨hn0, hgeom⟩ := max_le_iff.mp hn
  exact centred_seven_quarters hg hi.1 (single_of_loss hg hi (by omega)) (by omega) hm

/-- Structural theorem below seven quarters of the number of hull vertices. -/
theorem classification (hn : threshold ≤ P.card) (hg : General P)
    (hi : SingleInterior P p) (hm : 4 * (lines P).card < 7 * (P.card-1)) :
    ∃ h : ℕ, InModel P p h := by
  obtain ⟨hn0, hgeom⟩ := max_le_iff.mp hn
  exact centred_strict hg hi.1 (single_of_loss hg hi (by omega)) (by omega) hm

theorem lower (hn : threshold ≤ P.card) (hg : General P) (hi : SingleInterior P p) :
    3 * orderFor P.card ≤ (lines P).card := by
  by_cases hm : 4 * (lines P).card < 7 * (P.card-1)
  · obtain ⟨h, hs⟩ := classification hn hg hi hm
    exact hs.lower
  · have := threshold_ge
    have := orderFor_bounds P.card
    omega

/-- Exact extremal value for every sufficiently large n. -/
theorem minimum (hn : threshold ≤ n) : IsLeast (spectrum n) (6 * (n / 4) + 3) := by
  have := threshold_ge
  constructor
  · obtain ⟨P, hc, hg, hi, hd, _⟩ := upper_all (show 6 ≤ n by omega)
    exact ⟨P, 0, hc, hg, hi, by unfold orderFor at hd; omega⟩
  · rintro m ⟨P, p, rfl, hg, hi, rfl⟩
    have := lower hn hg hi
    unfold orderFor at this
    omega

/-- The entire low end of the spectrum, including realizability at every step. -/
theorem spectrum_iff (hn : threshold ≤ n) (hm : 4 * m < 7 * (n-1)) :
    m ∈ spectrum n ↔ ∃ k : ℕ, m = 6 * (n / 4) + 3 + 6 * k := by
  have := threshold_ge
  constructor
  · rintro ⟨P, p, rfl, hg, hi, rfl⟩
    obtain ⟨h, he⟩ := classification hn hg hi hm
    obtain ⟨k, hk⟩ := he.gap
    exact ⟨k, by unfold orderFor at hk; omega⟩
  · rintro ⟨k, hk⟩
    let h := 2 * (n / 4 + k) + 1
    have ho : Odd h := ⟨_, rfl⟩
    obtain ⟨P, hc, hg, hi, hd, _⟩ := upper_interval (show 3 ≤ h by unfold h; omega) ho
      (show 6 ≤ n by omega) (by unfold h; omega) (by unfold h; omega)
    exact ⟨P, 0, hc, hg, hi, by unfold h at hd; omega⟩

theorem equality_iff (hn : threshold ≤ P.card) (hg : General P) (hi : SingleInterior P p) :
    (lines P).card = 3 * orderFor P.card ↔
    ∃ F : PlaneMap, F p = 0 ∧ P.image F ⊆ model (orderFor P.card) := by
  have := threshold_ge
  have := orderFor_bounds P.card
  constructor
  · intro he
    obtain ⟨h, hs⟩ := classification hn hg hi (by omega)
    have ht : h = orderFor P.card := by have := hs.directions; omega
    exact ht ▸ hs.embedding
  · rintro ⟨F, _, hs⟩
    apply le_antisymm _ (lower hn hg hi)
    have hl := card_le_card (codes_mono hs)
    rw [card_codes_affine, ← card_lines, ← card_lines,
      card_lines_model (by omega) (orderFor_odd _)] at hl
    exact hl

/-- The model contains the configuration with exactly the indicated number of
vertices removed. In particular the excess in directions can only be 6k. -/
theorem stability (hn : threshold ≤ P.card) (hg : General P) (hi : SingleInterior P p)
    (hm : 4 * (lines P).card < 7 * (P.card-1)) :
    ∃ (k : ℕ) (F : PlaneMap),
      let h := orderFor P.card + 2 * k
      F p = 0 ∧ (lines P).card = 3 * orderFor P.card + 6 * k ∧
      P.image F ⊆ model h ∧
      (model h \ P.image F).card = 2 * orderFor P.card + 1 - P.card + 4 * k ∧
      (model h \ P.image F).card ≤ 3 + 4 * k := by
  obtain ⟨h, hs⟩ := classification hn hg hi hm
  obtain ⟨k, hk⟩ := hs.gap
  obtain ⟨F, hf, he, hd, hl⟩ := hs.stability
  have := hs.directions
  have horder : orderFor P.card + 2 * k = h := by omega
  refine ⟨k, F, ?_⟩
  dsimp only
  rw [horder]
  exact ⟨hf, hk, he, by omega, by omega⟩

/-- At sizes 4q+3 every minimizer is the complete model, up to affine equivalence. -/
theorem equality_full (hn : threshold ≤ P.card) (hg : General P) (hi : SingleInterior P p)
    (hr : P.card % 4 = 3) (he : (lines P).card = 3 * orderFor P.card) :
    ∃ F : PlaneMap, F p = 0 ∧ P.image F = model (orderFor P.card) := by
  obtain ⟨F, hf, hs⟩ := (equality_iff hn hg hi).mp he
  refine ⟨F, hf, eq_of_subset_of_card_le hs ?_⟩
  rw [card_model (orderFor_odd _).pos (orderFor_odd _), card_image_of_injective _ F.injective]
  unfold orderFor
  omega

end Directions
