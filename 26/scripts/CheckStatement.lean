import Directions.JamisonLiteral
import Directions.JamisonEscapeClassification

noncomputable section
open Finset Complex
open scoped Classical
open Directions Directions.Literal Directions.RimSpectrum
namespace CoordinateAudit

/-!
A check of the manuscript and the wider formal classification in elementary coordinates.

The only local definitions used in the final statements are Bad, Rim,
Centred, Full and First, all given below. The three definitions from
Directions.Literal use only Cartesian determinants, ordinary slopes (with
none for vertical lines) and affine combinations of cosine and sine.
The projections onto the fields of RimSpectrum.Conclusions occur only
in the proofs.
-/

def Bad (P : Finset ℂ) (m : ℕ) : Prop :=
  NoThreeCollinear P ∧ (slopes P).card = m ∧ ¬ AffineRegularSubset P m

def Rim (P : Finset ℂ) (h : ℕ) : Prop :=
  0 < h ∧ ∃ (g : ℂ) (F : ℂ ≃ᵃ[ℝ] ℂ), ‖g‖ = 1 ∧
    (g^h ≠ 1 ∧ (g^h)^2 ≠ 1 ∧ (g^h)^3 ≠ 1) ∧
    ∀ p ∈ P, (F p)^h = 1 ∨ (F p)^h = g^h

def Centred (P : Finset ℂ) (h : ℕ) : Prop :=
  Odd h ∧ ∃ F : ℂ ≃ᵃ[ℝ] ℂ, 0 ∈ P.image F ∧
    ∀ p ∈ P, F p = 0 ∨ (F p)^h = 1 ∨ (F p)^h = I^h

def Full (P : Finset ℂ) (h : ℕ) : Prop :=
  ∃ F : ℂ ≃ᵃ[ℝ] ℂ, ∀ z : ℂ, z ∈ P.image F ↔ z = 0 ∨ z^h = 1 ∨ z^h = I^h

def First (n : ℕ) : ℕ :=
  6 * (n/4) + if n % 4 = 0 then 0 else 3

variable {P : Finset ℂ} {m h : ℕ} {g z : ℂ}

theorem bad_iff :
    Bad P m ↔ General P ∧ (lines P).card = m ∧ ¬ Jet.fits P := by
  unfold Bad
  rw [no_three_iff, card_slopes]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro he
  subst m
  exact not_congr affine_regular_iff

theorem rim_mem (hh : 0 < h) (hg : ‖g‖ = 1) :
    z ∈ Turn.Petals.layers g h 2 ↔ z^h = 1 ∨ z^h = g^h := by
  rw [← mem_roots (x := z) hh, ← mem_layer (x := z) hh (unit_ne hg),
    Turn.Petals.mem_layers]
  constructor
  · rintro ⟨i,hi,u,hu,rfl⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact Or.inl (by simpa using hu)
    · right
      exact mem_image.mpr ⟨u,hu,by simp⟩
  rintro (hz|hz)
  · exact ⟨0, by decide, z, hz, by simp⟩
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  exact ⟨1, by decide, u, hu, by simp⟩

theorem rim_iff : Circular P h ↔ Rim P h := by
  constructor
  · rintro ⟨g,F,hg,hd,hs⟩
    have hh : 0 < h := Nat.pos_of_ne_zero (fun hz =>
      hd 1 (by decide) (by decide) (by simp [hz]))
    refine ⟨hh,g,F,hg,⟨?_,hd 2 (by decide) (by decide),
      hd 3 (by decide) (by decide)⟩,?_⟩
    · simpa using hd 1 (by decide) (by decide)
    · intro p hp
      exact (rim_mem hh hg).mp (hs (mem_image_of_mem F hp))
  rintro ⟨hh,g,F,hg,⟨h₁,h₂,h₃⟩,hs⟩
  refine ⟨g,F,hg,?_,?_⟩
  · intro j hj hj'
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl
    · simpa using h₁
    · exact h₂
    · exact h₃
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  exact (rim_mem hh hg).mpr (hs p hp)

theorem centred_iff : Central P h ↔ Centred P h := by
  constructor
  · rintro ⟨ho,D,hD,hc⟩
    obtain ⟨F,hF⟩ := affineClass_eq_iff.mp hc
    refine ⟨ho,F,hF.symm ▸ zero_mem_deletion ho hD,?_⟩
    intro p hp
    have hmem : F p ∈ deletion h D := hF ▸ mem_image_of_mem F hp
    exact (mem_insert.mp (deletion_subset h D hmem)).imp_right (mem_rim ho.pos).mp
  rintro ⟨ho,F,hz,hs⟩
  have hu : P.image F ⊆ model h := by
    intro z hmem
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hmem
    exact mem_insert.mpr ((hs p hp).imp_right (mem_rim ho.pos).mpr)
  refine ⟨ho, rim h \ P.image F, sdiff_subset, affineClass_eq_iff.mpr ⟨F,?_⟩⟩
  ext z
  constructor
  · intro hmem
    exact mem_sdiff.mpr ⟨hu hmem, fun ht => (mem_sdiff.mp ht).2 hmem⟩
  intro hmem
  obtain ⟨hm,hd⟩ := mem_sdiff.mp hmem
  rcases mem_insert.mp hm with rfl|hw
  · exact hz
  by_contra hn
  exact hd (mem_sdiff.mpr ⟨hw,hn⟩)

theorem full_iff (hh : 0 < h) :
    affineClass P = affineClass (model h) ↔ Full P h := by
  rw [affineClass_eq_iff]
  constructor
  · rintro ⟨F,hF⟩
    refine ⟨F,fun z => ?_⟩
    rw [hF,model,mem_insert,mem_rim hh]
  rintro ⟨F,hF⟩
  refine ⟨F,?_⟩
  ext z
  rw [hF,model,mem_insert,mem_rim hh]

theorem first_eq (n : ℕ) : First n = 3 * firstOrder n := by
  unfold First firstOrder
  split <;> omega

theorem band {n : ℕ} {c : ℝ} (hm : (m:ℝ) ≤ c*n) : InBand (c-3/2) n m := by
  simpa only [InBand, add_sub_cancel] using hm

/-- All three descriptions of failure and the least possible number of directions.
The same size threshold works throughout the chosen closed interval of ratios. -/
theorem literal_classification {c : ℝ} (hc : 3/2 < c) (hu : c < 69880/45961) :
    ∃ N : ℕ,
      (∀ P : Finset ℂ, N ≤ P.card → ∀ m : ℕ, (m:ℝ) ≤ c*P.card →
        (Bad P m ↔ ∃ h : ℕ, m = 3*h ∧ (Rim P h ∨ Centred P h))) ∧
      (∀ P : Finset ℂ, NoThreeCollinear P → N ≤ P.card →
        ((slopes P).card : ℝ) = 3*((P.card:ℝ)-1)/2 →
        (¬ AffineRegularSubset P (slopes P).card ↔
          P.card % 4 = 3 ∧ Full P (P.card/2))) ∧
      (∀ n : ℕ, N ≤ n → ∀ m : ℕ, (m:ℝ) ≤ c*n →
        ((∃ P : Finset ℂ, P.card = n ∧ Bad P m) ↔
          3 ∣ m ∧ First n ≤ m)) ∧
      (∀ n : ℕ, N ≤ n →
        IsLeast {m : ℕ | ∃ P : Finset ℂ, P.card = n ∧ Bad P m} (First n)) := by
  obtain ⟨N,H⟩ := jamison_lossless_classification hc hu
  refine ⟨max N 2,?_,?_,?_,?_⟩
  · intro P hn m hm
    rw [bad_iff,H.forms P ((le_max_left ..).trans hn) m (band hm)]
    simp_rw [rim_iff,centred_iff]
  · intro P hp hn he
    rw [threshold_eq,card_slopes] at he
    have hpos : 0 < P.card/2 := by omega
    rw [slope_polygon_iff]
    exact (H.endpoint P (no_three_iff.mp hp) ((le_max_left ..).trans hn) he).trans
      (and_congr_right fun _ => full_iff hpos)
  · intro n hn m hm
    simp_rw [bad_iff,first_eq]
    exact H.counts n ((le_max_left ..).trans hn) m (band hm)
  intro n hn
  simp_rw [bad_iff,first_eq]
  exact H.least n ((le_max_left ..).trans hn)

#print axioms literal_classification
#print axioms Directions.jamison_lossless_classification
#print axioms Directions.jamison_explicit
#print axioms Directions.jamison_uniform_chief
#print axioms Directions.jamison_plane_levels
#print axioms Directions.jamison_length_at_equilibrium
#print axioms Directions.jamison_uniform_classification
#print axioms Directions.jamison_classification_1502

end CoordinateAudit
