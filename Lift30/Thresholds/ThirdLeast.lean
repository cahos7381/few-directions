/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdGlobal
/-!
# All six residues over any real subfield of admissible order at most six
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


theorem only_four_six (hb : OrderBound K 6) (ha : Admissible K h) : h=4 ∨ h=6 := by
  have := ha.1
  have := hb _ ha
  have he := (hb.maximal ha (by omega)).even
  rw [Nat.even_iff] at he
  omega

theorem same_spectrum (hb : OrderBound K 6) :
    SpectrumAll K n m ↔ SpectrumAll ⊥ n m := by
  constructor
  · rintro ⟨h,hh,ha⟩
    refine ⟨h,hh,?_⟩
    rcases only_four_six hb ha with rfl|rfl
    · exact four_admissible _
    exact six_admissible _
  rintro ⟨h,hh,ha⟩
  refine ⟨h,hh,?_⟩
  rcases only_four_six rat_bound ha with rfl|rfl
  · exact four_admissible _
  exact six_admissible _

def Hexagons (K : IntermediateField ℚ ℝ) (P : Finset ℂ) : Prop :=
  ∃ q T g, 0<q ∧ UnitStep K 6 g ∧ P=Drop.chain T g 6 q

theorem Hexagons.result (o : Hexagons K P) (hb : OrderBound K 6) :
    General P ∧ Over K P ∧ (lines P).card+6=2*P.card := by
  obtain ⟨q,T,g,hq,hg,rfl⟩ := o
  have hl : Largest K 6 := ⟨six_admissible _,hb⟩
  obtain ⟨U,hU⟩ := hg.realize hl
  obtain ⟨⟨hp,he,_,_,_⟩,_⟩ := hU.2 q hq
  have hc := he.image_affine U.symm
  have hs := over_image (of_coordinates hp) U.symm
  unfold Drop.chain at hs hc
  rw [image_affine_symm] at hs hc
  refine ⟨hc.image_affine T,over_image hs T,?_⟩
  rw [chain_count T hq (by decide) hg.unit (hg.aperiodic hl),
    chain_card T q (by decide) hg.unit (hg.aperiodic hl)]
  omega

theorem hexagons (h : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) (P : Finset ℂ), OrderBound K 6 → N≤P.card →
      (General P ∧ Over K P ∧ (lines P).card+6=2*P.card ↔ Hexagons K P) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨max N (10^6),fun K P hb hn => ⟨?_,fun ho => ho.result hb⟩⟩
  rintro ⟨hg,hp,he⟩
  obtain ⟨q,F,hs⟩ := peak_of hg hp (by omega) (le_refl 6) hb he.le
    (hN P hg (by omega) (by omega))
  obtain ⟨T,g,ha,hh⟩ := hs.chain hp
  exact ⟨q,T,g,by have := hs.size;omega,ha,hh⟩

/-- Geometric tests only, with no direction count in the definition. -/
def Winner (K : IntermediateField ℚ ℝ) (P : Finset ℂ) : Prop :=
  (P.card%6=0 ∧ Hexagons K P) ∨
    (FourResidue P.card ∧ Four P K) ∨
    (ThreeResidue P.card ∧ Models K P)

theorem winners (h : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) (P : Finset ℂ), OrderBound K 6 → N≤P.card →
      (General P ∧ Over K P ∧ (lines P).card=Arithmetic.minimum P.card ↔ Winner K P) := by
  obtain ⟨N,hN⟩ := hexagons h
  obtain ⟨L,hL⟩ := Gram.small_fields h
  obtain ⟨J,hJ⟩ := small_fields h
  refine ⟨max (max N L) (max J 7),?_⟩
  intro K P hb hn
  unfold Winner
  rw [←hN K P hb (by omega),←hL K P hb (by omega)]
  have hg : ThreeResidue P.card → (General P ∧ Over K P ∧ (lines P).card+3=2*P.card ↔
      Models K P) := fun hr => hJ K P hb (by omega) (by
    unfold ThreeResidue at hr
    rw [Nat.odd_iff];omega)
  rw [show (ThreeResidue P.card ∧ Models K P) ↔
      (ThreeResidue P.card ∧ General P ∧ Over K P ∧ (lines P).card+3=2*P.card)
      from and_congr_right (fun hr => (hg hr).symm)]
  unfold Arithmetic.minimum Arithmetic.saving FourResidue ThreeResidue
  by_cases hu : General P
  · by_cases hv : Over K P
    · simp only [hu,hv,true_and]
      split_ifs <;> omega
    simp [hv]
  simp [hu]

theorem minima (h : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) (P : Finset ℂ), OrderBound K 6 → N≤P.card →
      IsLeast {m | FrameCount K P.card m} (Arithmetic.minimum P.card) ∧
      IsLeast {m | FieldCount K P.card m} (Arithmetic.minimum P.card) ∧
      IsLeast {m | LatticeCount P.card m} (Arithmetic.minimum P.card) ∧
      (General P ∧ Over K P ∧ (lines P).card=Arithmetic.minimum P.card ↔ Winner K P) := by
  obtain ⟨N,hN⟩ := winners h
  obtain ⟨M,hM⟩ := h.rational_minimum
  obtain ⟨L,hL⟩ := h.all
  refine ⟨max (max N M) L,?_⟩
  intro K P hb hn
  have hf : {m | FrameCount K P.card m}={m | FrameCount ⊥ P.card m} := by
    ext m
    exact (hL _ _ (by omega) K).1.trans
      ((same_spectrum hb).trans (hL _ _ (by omega) ⊥).1.symm)
  have hp : {m | FieldCount K P.card m}={m | FieldCount ⊥ P.card m} := by
    ext m
    exact (hL _ _ (by omega) K).2.trans
      ((same_spectrum hb).trans (hL _ _ (by omega) ⊥).2.symm)
  rw [hf,hp]
  obtain ⟨ha,hb',hc⟩ := hM P.card (by omega)
  exact ⟨ha,hb',hc,hN _ _ hb (by omega)⟩

end Directions.BandGap.Lift.Drop.Gram.Three
