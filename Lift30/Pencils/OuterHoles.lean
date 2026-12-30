/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.OuterOrbit
/-!
# Only endpoint diagonals can be missing in the case of strict slack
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


theorem products_lower (hu : UnitSet P) (hn : 3≤P.card) : P.card ≤ (products P).card := by
  rw [prod_card,←card_lines]
  exact Jet.lower hu.general hn

theorem halo_lower (hu : UnitSet P) (ha : AntipodeFree P) (hn : 2≤P.card) :
    P.card+1 ≤ (halo P).card := by
  have hh : 0∉P := fun h => unit_ne (hu _ h) rfl
  rw [halo_count hu,←card_lines,←card_insert_of_notMem hh]
  exact Jet.lower (general_insert_zero hu ha) (by rw [card_insert_of_notMem hh];omega)

def holes (P : Finset ℂ) := (P*P) \ products P

theorem holes_card (hu : UnitSet P) :
    (holes P).card+(products P).card=(P*P).card := by
  apply card_sdiff_add_card_eq_card
  intro z hz
  obtain ⟨x,hx,y,hy,_,rfl⟩ := (mem_products hu).mp hz
  exact mul_mem_mul hx hy

theorem holes_four (hu : UnitSet P) (he : (products P).card+4=2*P.card) :
    (holes P).card≤2 := by
  have := holes_card hu
  suffices h : (P*P).card+2≤2*P.card by omega
  obtain ⟨A,rfl⟩ := exists_lift hu
  have h₀ : coords (A*A)=coords A*coords A := image_mul (Units.coeHom ℂ)
  rw [←h₀,card_coords,card_coords]
  rw [prod_card,card_codes_units hu,card_coords] at he
  rcases (missing A).eq_empty_or_nonempty with h|h
  · have hm := card_le_card (sdiff_eq_empty_iff_subset.mp h)
    omega
  exact (Turn.Critical.EdgeCase.size_full (A:=A) ⟨hu,he,h⟩).le

theorem holes_small (hu : UnitSet P) (he : (products P).card+4≤2*P.card) :
    (holes P).card=0 ∨ ((holes P).card≤2 ∧ (products P).card+4=2*P.card) := by
  rcases he.eq_or_lt with he|he
  · exact .inr ⟨holes_four hu he,he⟩
  have := holes_card hu
  rw [prod_card] at *
  have := codes_eq_square hu (by omega)
  left;omega

theorem holes_both (hu : UnitSet A) (hv : UnitSet B)
    (ha : A.card≤(products A).card) (hb : B.card≤(products B).card)
    (hoa : InOrbit A h) (hob : InOrbit B h) (hh : 0<h)
    (hn : (products A).card+(products B).card+h+4≤2*A.card+2*B.card) :
    (holes A).card+(holes B).card≤2 := by
  have h₁ := hoa.card hh hu
  have h₂ := hob.card hh hv
  have := holes_card hu
  have := (hoa.mul hoa).card hh (unit_mul hu hu)
  have := holes_small hu (by omega)
  have := holes_small hv (by omega)
  omega

theorem covered_diagonal (hu : UnitSet M) (hx : x∈M) (hh : 0<h)
    (hn : h+2<2*(tip M x h).card) : x*x∈products M := by
  obtain ⟨S,hsub,hcard,horb⟩ := block hu hh hx hx hn hn
  have h₁ := mul_ne_zero (unit_ne (hu _ hx)) (unit_ne (hu _ hx))
  have hc : S = Directions.layer h (x*x) := eq_of_subset_of_card_le
    (fun _ hz => (mem_layer hh h₁).mpr (horb _ hz)) (by rw [card_layer hh h₁,hcard])
  exact hsub (by rw [hc,mem_layer hh h₁])

theorem Rows.hole_bound (o : Rows P A M B α β)
    (hm : ∀ x∈M,x*x∈products P) :
    (P*P).card ≤ (products P).card+(holes A).card+(holes B).card := by
  have ht : P*P ⊆ products P ∪ holes A ∪ holes B := by
    intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hp
    by_cases he : x=y
    · subst y
      by_cases hc : x*x∈products P
      · exact mem_union_left _ (mem_union_left _ hc)
      rw [o.join] at hx
      rcases mem_union.mp hx with ha|hb
      · rcases mem_union.mp ha with ha|hm'
        · exact mem_union_left _ (mem_union_right _
            (mem_sdiff.mpr ⟨mul_mem_mul ha ha,fun h => hc (image_mono _ (codes_mono o.subA) h)⟩))
        exact (hc (hm _ hm')).elim
      exact mem_union_right _
        (mem_sdiff.mpr ⟨mul_mem_mul hb hb,fun h => hc (image_mono _ (codes_mono o.subB) h)⟩)
    exact mem_union_left _ (mem_union_left _ (included o.unit hx hy he))
  exact (card_le_card ht).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    (card_union_le _ _) _))

end Directions.BandGap.Lift.Drop.Gram.Three
