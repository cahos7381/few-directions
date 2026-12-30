/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.GramRemoval
/-!
# Exact four-saving configurations on an ellipse over small fields
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes


theorem four_small (hu : UnitSet P) (he : (codes P).card+4=2*P.card) :
    (P*P).card<2*P.card := by
  obtain ⟨A,rfl⟩ := exists_lift hu
  have h₀ : coords (A*A)=coords A*coords A := image_mul (Units.coeHom ℂ)
  rw [←h₀,card_coords,card_coords]
  rw [card_codes_units hu,card_coords] at he
  rcases (missing A).eq_empty_or_nonempty with h|h
  · have hm := card_le_card (sdiff_eq_empty_iff_subset.mp h)
    omega
  have := Turn.Critical.EdgeCase.size_full (A:=A) ⟨hu,he,h⟩
  omega

/-- In any field with bounded admissible orders, the only shape tests are
the first and last layers and the number of missing points in between. -/
theorem two_endpoints (hb : OrderBound K t) (hn : t<P.card) (hu : UnitSet P) :
    Over K P ∧ (codes P).card+4=2*P.card ↔
    ∃ a g h k, Corona.Cut P a g h k ∧ h≤t ∧ Compatible K h g ∧
      (products (tip P a h)).card+(products (flank P a g h k)).card+
      2*Corona.loss P a g h k+4=2*(tip P a h).card+h := by
  constructor
  · rintro ⟨hp,he⟩
    have hv : 5≤P.card := by have := hb.six;omega
    have hc : 2≤Corona.classes P :=
      le_of_not_gt (fun h => hn.not_ge (pure_small hu hp hv (by omega) hb))
    obtain ⟨a,g,h,c⟩ := (product_classification P _).mp ⟨hu,rfl,hc,four_small hu he⟩
    have hg := compatible c hp hv
    exact ⟨a,g,h,_,c,hg.bound hb,hg,(ends_iff c).mp he⟩
  rintro ⟨a,g,h,k,c,_,hg,he⟩
  exact ⟨hg.over (unit_ne c.frame.anchor) c.sub,(ends_iff c).mpr he⟩

structure Elliptic (P : Finset ℂ) (K : IntermediateField ℚ ℝ)
    (F : PlaneMap) (a g : ℂ) (h k : ℕ) : Prop where
  frame : Corona.Frame a g h k
  compatible : Compatible K h g
  removal : Removal (P.image F) a g h k

theorem Elliptic.result (o : Elliptic P K F a g h k) :
    OnEllipse P ∧ Over K P ∧ (lines P).card+4=2*P.card := by
  have hs := o.removal.sub
  have hf := over_image (o.compatible.over (unit_ne o.frame.anchor) hs) F.symm
  rw [image_affine_symm] at hf
  refine ⟨⟨F,fun _ hx => o.frame.unit _ (hs (mem_image_of_mem _ hx))⟩,hf,?_⟩
  have he := ((removal_iff o.frame hs).mpr o.removal).codes o.frame hs
  rwa [card_codes_affine,←card_lines,card_image_of_injective _ F.injective] at he

theorem ellipse (hb : OrderBound K 6) (hn : 7≤P.card) :
    OnEllipse P ∧ Over K P ∧ (lines P).card+4=2*P.card ↔
    ∃ F a g h k, Elliptic P K F a g h k := by
  constructor
  · rintro ⟨⟨F,hF⟩,hp,he⟩
    have hu : UnitSet (P.image F) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact hF _ hx
    have hc := card_image_of_injective P F.injective
    have hm : (codes (P.image F)).card+4=2*(P.image F).card := by
      rw [card_codes_affine,←card_lines,hc,he]
    obtain ⟨a,g,h,k,c,_,hg,_⟩ := (two_endpoints hb (by omega) hu).mp ⟨over_image hp F,hm⟩
    exact ⟨F,a,g,h,k,c.frame,hg,(removal_iff c.frame c.sub).mp
      ((cut_table c (hg.orders hb c.frame.pos)).mp hm)⟩
  rintro ⟨_,_,_,_,_,o⟩
  exact o.result

theorem rat_bound : OrderBound (⊥ : IntermediateField ℚ ℝ) 6 := by
  intro j hj
  have h : Eligible 1 j := admissible_eligible (by rw [IntermediateField.finrank_bot]) hj
  have := h.one
  omega

end Directions.BandGap.Lift.Drop.Gram
