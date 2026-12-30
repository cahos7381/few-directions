/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.OuterReal
/-!
# The bounded-order classification for all savings at least three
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


/-- Every option uses actual coordinates and has an explicit converse. -/
def Catalogue (K : IntermediateField ℚ ℝ) (P : Finset ℂ) (s : ℕ) : Prop :=
  (∃ F : PlaneMap, Outer K (P.image F) s) ∨
  (s=4 ∧ Gram.Hyperbolic P K) ∨
  (s=3 ∧ ∃ F : PlaneMap, (∃ α δ, Parabolic (P.image F) α δ) ∨
    (∃ α β k d₀, Hyperbolic (P.image F) α β k d₀ ∧ β+β⁻¹∈K))

theorem Catalogue.result (o : Catalogue K P s) (hn : 9≤P.card) :
    General P ∧ Over K P ∧ (lines P).card+s=2*P.card := by
  have h : ∀ F : PlaneMap, General (P.image F) → Over K (P.image F) →
      (codes (P.image F)).card+s=2*(P.image F).card →
      General P ∧ Over K P ∧ (lines P).card+s=2*P.card := by
    intro F hg hp he
    have hu := hg.image_affine F.symm
    have hv := over_image hp F.symm
    rw [image_affine_symm] at hu hv
    rw [card_codes_affine,card_image_of_injective _ F.injective,←card_lines] at he
    exact ⟨hu,hv,he⟩
  rcases o with ⟨F,hF⟩|⟨rfl,hF⟩|⟨rfl,F,hF⟩
  · obtain ⟨hu,hp,he⟩ := hF.result
    exact h F hu.general hp he
  · exact hF.result (by omega)
  rcases hF with ⟨_,_,hF⟩|⟨_,_,_,_,hF,ht⟩
  · exact h F hF.general (hF.over K) (hF.count
      (by rw [card_image_of_injective _ F.injective];omega))
  exact h F hF.general (hF.over ht) hF.count_all

theorem catalogue (hg : General P) (hp : Over K P) (hb : OrderBound K t)
    (hn : 4*t+1<P.card) (hs : 3≤s) (he : (lines P).card+s=2*P.card)
    (ha : ∃ F : PlaneMap, Alternatives (P.image F)) : Catalogue K P s := by
  obtain ⟨F,hF⟩ := ha
  have hv := hg.image_affine F
  have hk := over_image hp F
  have hc := card_image_of_injective P F.injective
  have hl := card_codes_affine F P
  have ht := hb.six
  rw [card_lines] at he
  have he' : (codes (P.image F)).card+s=2*(P.image F).card := by omega
  rcases hF with hd|hr|hh|⟨p,r,hout⟩
  · have hu : UnitSet (P.image F) := by
      by_cases hz : 0∈P.image F
      · have hw : UnitSet ((P.image F).erase 0) := fun _ hx =>
          (hd _ (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
        have hv' : General (insert 0 ((P.image F).erase 0)) := by rwa [insert_erase hz]
        have := card_erase_of_mem hz
        have hq := outer_no_centre hw (hk.mono (erase_subset ..)) hb (hv'.antipodeFree hw)
          (by omega)
        rw [insert_erase hz] at hq
        omega
      exact fun _ hx => (hd _ hx).resolve_left (fun h => hz (h ▸ hx))
    exact .inl ⟨F,(outer_iff hb (by omega) hs).mp ⟨hu,hk,he'⟩⟩
  · have := para_lower hr
    have h₃ : s=3 := by omega
    subst s
    exact .inr (.inr ⟨rfl,F,.inl ((parabola_all (by omega)).mp ⟨hr,he'⟩)⟩)
  · have hu : ∀ x∈P.image F,Hyp x := by
      by_cases hz : 0∈P.image F
      · have hw : ∀ x∈(P.image F).erase 0,Hyp x := fun _ hx =>
          (hh _ (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
        have := card_erase_of_mem hz
        have := hyper_centre hv hz (erase_subset ..) hw (by omega)
        omega
      exact fun _ hx => (hh _ hx).resolve_left (fun h => hz (h ▸ hx))
    have := hyper_lower hu
    rcases (show s=3 ∨ s=4 by omega) with rfl|rfl
    · exact .inr (.inr ⟨rfl,F,.inr ((hyperbola_all (by omega)).mp ⟨hu,hk,he'⟩)⟩)
    exact .inr (.inl ⟨rfl,F,(Hyper.criterion (by omega) hu).mp ⟨hk,by rwa [card_lines]⟩⟩)
  have := hb.outlier hp hout
  omega

theorem all_catalogue (h : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) t (P : Finset ℂ) s, OrderBound K t →
      N≤P.card → 4*t+1<P.card → 3≤s →
      (General P ∧ Over K P ∧ (lines P).card+s=2*P.card ↔ Catalogue K P s) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun _ _ P _ hb hn ht hs => ⟨?_,fun o => o.result (by have := hb.six;omega)⟩⟩
  rintro ⟨hg,hp,he⟩
  exact catalogue hg hp hb ht hs he (hN _ hg hn (by omega))

end Directions.BandGap.Lift.Drop.Gram.Three
