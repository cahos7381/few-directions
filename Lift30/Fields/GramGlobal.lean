/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.GramHyperField
/-!
# The four-saving classification in general position over small fields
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


/-- Hyperbolic runs have real step greater than one. -/
def Hyperbolic (P : Finset ℂ) (K : IntermediateField ℚ ℝ) : Prop :=
  ∃ F : PlaneMap, ∃ α β k, Hyper.Run (P.image F) α β k ∧ β+β⁻¹∈K

theorem Hyperbolic.result (o : Hyperbolic P K) (hn : 8≤P.card) :
    General P ∧ Over K P ∧ (lines P).card+4=2*P.card := by
  obtain ⟨F,α,β,k,hr,ht⟩ := o
  have hg := (Hyper.general hr.hyp).image_affine F.symm
  have hp := over_image (hr.over ht) F.symm
  rw [image_affine_symm] at hp hg
  have hc := card_image_of_injective P F.injective
  have he := hr.count (by have := hr.size;omega)
  rw [card_lines_affine,hc] at he
  exact ⟨hg,hp,he⟩

theorem signed_order (hg : General P) (hp : Over K P) (hx : x∈P)
    (hc : CentredEllipse P x) (hn : 148≤P.card) (hm : (lines P).card+4=2*P.card)
    (he : Even P.card) : Admissible K (P.card-1) := by
  obtain ⟨F,f,_,hf,_⟩ := EvenRim.signed hg hx hc hn hm he
  have ho : Odd (P.card-1) := by rw [Nat.even_iff] at he;rw [Nat.odd_iff];omega
  refine orbit_admissible (z:=1) hp F (by omega) ?_
  intro w hw
  rw [mul_one,hf,EvenRim.shape,codes_centre (EvenRim.boundary_unit ho _),EvenRim.radii ho]
  exact mem_union_right _ hw

theorem conics (hg : General P) (hp : Over K P) (hb : OrderBound K t)
    (hn : 275≤P.card) (ht : t+3<P.card) (hm : (lines P).card+4=2*P.card)
    (ha : ∃ F : PlaneMap, Alternatives (P.image F)) :
    OnEllipse P ∨ Hyperbolic P K := by
  obtain ⟨F,hF⟩ := ha
  have hv := hg.image_affine F
  have hc := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  rcases hF with hd|hr|hh|⟨p,r,ho⟩
  · have hu : EllipseOrCentre P := ⟨F,fun _ hx => hd _ (mem_image_of_mem _ hx)⟩
    rcases hu.cases with h|⟨x,hx,he⟩
    · exact .inl h
    rcases Nat.even_or_odd P.card with he'|ho'
    · have := hb _ (signed_order hg hp hx he (by omega) hm he')
      omega
    have := hb _ (pentagon_admissible hg hp hx he hn hm ho').2
    omega
  · have h := para_lower hr
    rw [←card_lines] at h
    omega
  · have hz : 0∉P.image F := by
      intro h
      have h₁ := card_erase_of_mem h
      have h₂ : ∀ x∈(P.image F).erase 0, Hyp x :=
        fun _ hx => (hh _ (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
      have h₃ := hyperbola_with_centre hv h (erase_subset ..) h₂ (by omega)
      rw [←card_lines] at h₃
      omega
    have h₁ : ∀ x∈P.image F, Hyp x := fun _ hx =>
      (hh _ hx).resolve_left (fun h => hz (h ▸ hx))
    exact .inr ⟨F,(Hyper.criterion (by omega) h₁).mp ⟨over_image hp F,by omega⟩⟩
  exact (ht.not_ge (hb.outlier hp ho)).elim

def Ends (P : Finset ℂ) (K : IntermediateField ℚ ℝ) (t : ℕ) : Prop :=
  ∃ F : PlaneMap, ∃ a g h k, Corona.Cut (P.image F) a g h k ∧ h≤t ∧ Compatible K h g ∧
    (products (tip (P.image F) a h)).card+(products (flank (P.image F) a g h k)).card+
    2*Corona.loss (P.image F) a g h k+4=2*(tip (P.image F) a h).card+h

theorem Ends.result (o : Ends P K t) :
    General P ∧ Over K P ∧ (lines P).card+4=2*P.card := by
  obtain ⟨F,a,g,h,k,c,_,ho,hc⟩ := o
  have he : OnEllipse P := ⟨F,fun _ hx => c.unit _ (mem_image_of_mem _ hx)⟩
  have hf := over_image (ho.over (unit_ne c.frame.anchor) c.sub) F.symm
  rw [image_affine_symm] at hf
  have hm := (ends_iff c).mpr hc
  rw [card_codes_affine,←card_lines,card_image_of_injective _ F.injective] at hm
  exact ⟨he.general,hf,hm⟩

theorem bounded (h : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) t (P : Finset ℂ), OrderBound K t →
      N≤P.card → t+3<P.card →
      (General P ∧ Over K P ∧ (lines P).card+4=2*P.card ↔ Ends P K t ∨ Hyperbolic P K) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨max N 275,fun K t P hb hn ht => ?_⟩
  constructor
  · rintro ⟨hg,hp,hm⟩
    rcases conics hg hp hb (by omega) ht hm (hN P hg (by omega) (by omega)) with ⟨F,hF⟩|h
    · have hu : UnitSet (P.image F) := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact hF _ hx
      have hc := card_image_of_injective P F.injective
      exact .inl ⟨F,(two_endpoints hb (by omega) hu).mp
        ⟨over_image hp F,by rw [card_codes_affine,←card_lines,hc,hm]⟩⟩
    exact .inr h
  rintro (o|o)
  · exact o.result
  exact o.result (by omega)

def Four (P : Finset ℂ) (K : IntermediateField ℚ ℝ) : Prop :=
  (∃ F a g h k, Elliptic P K F a g h k) ∨ Hyperbolic P K

theorem small_fields (h : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) (P : Finset ℂ), OrderBound K 6 →
      N≤P.card → (General P ∧ Over K P ∧ (lines P).card+4=2*P.card ↔ Four P K) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨max N 275,fun K P hb hn => ?_⟩
  constructor
  · rintro ⟨hg,hp,hm⟩
    rcases conics hg hp hb (by omega) (by omega) hm
      (hN P hg (by omega) (by omega)) with he|h
    · exact .inl ((ellipse hb (by omega)).mp ⟨he,hp,hm⟩)
    exact .inr h
  rintro (⟨_,_,_,_,_,o⟩|o)
  · exact ⟨o.result.1.general,o.result.2⟩
  exact o.result (by omega)

theorem rational (h : Five) :
    ∃ N, ∀ P : Finset ℂ, N≤P.card →
      (General P ∧ Over ⊥ P ∧ (lines P).card+4=2*P.card ↔ Four P ⊥) := by
  obtain ⟨N,hN⟩ := small_fields h
  exact ⟨N,fun _ => hN _ _ rat_bound⟩

end Directions.BandGap.Lift.Drop.Gram
