/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryThirteen
public import Lift30.Incidence.ArbitrarySpectrum

/-!
# The unattainable successor in the unrestricted collinearity range
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Literal LinearBound

variable {P : Finset ℂ} {B : ℕ}

theorem ArbitraryChief.no_successor (ha : ArbitraryChief P 2) (hn : 9000000*2^7 ≤ P.card)
    (he : ¬EllipseOrCentre P) (hm : (lines P).card+19+2*(P.card%2) ≤ 2*P.card+2) :
    (lines P).card+19+2*(P.card%2) = 2*P.card+1 := by
  have hl : 2*P.card < (lines P).card+19+2*(P.card%2) :=
    lt_of_not_ge (fun h => he (ha.parity Wheel.ceiling hn h))
  obtain ⟨X,hX,hg,he',hc,_⟩ := ha
  obtain ⟨F,f,A,_,g⟩ := principal_of_two_thirds hg hX he' (D:=2) le_rfl
    (by omega) hn (by omega)
  have hF := card_image_of_injective P F.injective
  by_cases h : ((((P.image F) \ A).erase 0).image symmetry).card < 1
  · have g' : Principal (P.image F) A f 1 := ⟨g.standard,g.sub,g.onCurve,g.offCurve,h⟩
    have h' := OrbitGap.disc g' (by rw [card_lines_affine,hF];omega)
    exact (he ⟨F,fun x hx => h' _ (mem_image_of_mem _ hx)⟩).elim
  obtain ⟨G,h,p,hp⟩ := Wheel.shape_of_orbit g (by omega)
    (by rw [card_codes_affine,←card_lines,hF];omega) (by omega)
  have hG := card_image_of_injective (P.image F) G.injective
  have ht := hp.no_successor (by omega)
    (by rwa [card_codes_affine,card_codes_affine,←card_lines,hG,hF])
  rw [card_codes_affine,card_codes_affine,←card_lines,hG,hF] at ht
  omega

/-- In the high-cap case there is an empty direction count immediately
after the extremal one. No fixed bound on collinearities is needed for
this conclusion if a large conic is already given. -/
theorem bounded_wheel_successor (B : ℕ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → 4+P.card%2 ≤ B →
      ((LineBound P B ∧ ¬EllipseOrCentre P ∧
        (slopes P).card + 19 + 2*(P.card%2) ≤ 2*P.card+2) ↔
      ∃ F : PlaneMap, Wheel.Canonical (P.image F) B) := by
  obtain ⟨N,hN⟩ := bounded_chief 2 B le_rfl
  refine ⟨N+9000000*2^7,?_⟩
  intro P hn hB
  have ht : Wheel.threshold B P.card = 19+2*(P.card%2) := by
    unfold Wheel.threshold
    split_ifs <;> omega
  rw [card_slopes]
  constructor
  · rintro ⟨hb,he,hm⟩
    have ha := hN P hb (by omega) (by omega)
    have hl := ha.no_successor (by omega) he hm
    exact (ha.edge_iff hb (by omega)).mp ⟨he,by omega⟩
  rintro ⟨F,hc⟩
  obtain ⟨he,hm,hb⟩ := hc.pullback
  exact ⟨hb (by omega),he,by omega⟩

/-- The bound on all nonexceptional residues, for every fixed high cap. -/
theorem bounded_ellipse_two_extra (B : ℕ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, LineBound P B → N ≤ P.card → 4+P.card%2 ≤ B →
      P.card%30 ≠ 2+P.card%2 →
      (slopes P).card + 19 + 2*(P.card%2) ≤ 2*P.card+2 → EllipseOrCentre P := by
  obtain ⟨N,hN⟩ := bounded_wheel_successor B
  refine ⟨N,?_⟩
  intro P hb hn hB h hm
  by_contra he
  obtain ⟨F,hc⟩ := (hN P hn hB).mp ⟨hb,he,hm⟩
  have := hc.admissible.1
  rw [card_image_of_injective _ F.injective] at this
  exact h this

theorem wheel_or_long_line (k : ℕ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card →
      (slopes P).card + 19 + 2*(P.card%2) ≤ 2*P.card+2 →
      EllipseOrCentre P ∨ (∃ F : PlaneMap, Wheel.Canonical (P.image F) 5) ∨
      ∃ X ⊆ P, X.card = k ∧ Collinear ℝ (X : Set ℂ) := by
  obtain ⟨N,hN⟩ := line_or_principal 2 k le_rfl
  refine ⟨N+9000000*2^7,?_⟩
  intro P hn hm
  rw [card_slopes] at hm
  by_cases he : EllipseOrCentre P
  · exact Or.inl he
  rcases hN P (by omega) (by omega) with ha|hl
  · have hl := ha.no_successor (by omega) he hm
    have hb : LineBound P P.card := fun _ hs _ => card_le_card hs
    obtain ⟨F,h,p,v,ht⟩ := (ha.edge_iff hb (by omega)).mp ⟨he,by
      unfold Wheel.threshold
      split_ifs <;> omega⟩
    refine Or.inr (Or.inl ⟨F,h,p,v,?_⟩)
    unfold Wheel.Marked at ht ⊢
    have := card_image_of_injective P F.injective
    rw [ite_eq_left (by omega)] at ht ⊢
    obtain ⟨u,hu,r,hp,hr,hg,_⟩ := ht
    exact ⟨u,hu,r,hp,hr,hg,by omega⟩
  exact Or.inr (Or.inr hl)

end Directions.BandGap.Lift

