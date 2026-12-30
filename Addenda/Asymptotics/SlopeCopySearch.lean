module

public import Addenda.Asymptotics.SlopeCopyAreas

/-!
# A finite search for all adjacent vacancy counts, without a smallness assumption
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Copy

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid
open Real (pi)
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ} {a b d r : ℝ}
    {n m i j k l N : ℕ} {F L : PlaneMap} {ι : Type}
    {f h : ι → ℝ} {p q e : ι → ℂ}


def asks (n m k : ℕ) := ∃ (P : Finset ℂ) (i : ℕ),
  P.card=n ∧ OnEllipse P ∧ Set.InjOn Complex.re ↑P ∧ (lines P).card=m ∧
  i+1<m ∧ vacancies P i=k

def found (n m k N : ℕ) := ∃ S⊆roots N,S.card=n ∧ (products S).card=m ∧ Certificate S k

theorem adjacent (hP : Regular P) (hu : UnitSet (P.image F)) (hi : i+1<(lines P).card) :
    Certificate (P.image F) (vacancies P i) := by
  obtain ⟨a,ha⟩ := at_exists hP (show i<(lines P).card by omega)
  obtain ⟨b,hb⟩ := at_exists hP hi
  refine ⟨_,at_label hP hu ha,_,at_label hP hu hb,
    fun h => (ha.less hb (by omega)).ne (label_inj F (Units.ext h)),face_label hP F ha hb,?_⟩
  have := tally_label hP hu ha
  have := tally_label hP hu hb
  rw [vacancies,card_image_of_injective _ F.injective]
  omega

theorem asks.bound (h : asks n m k) (hn : 3≤n) :
    ∃ N,0<N ∧ N≤ceilingSize n ∧ found n m k N := by
  obtain ⟨P,i,rfl,he,hx,rfl,hi,rfl⟩ := h
  obtain ⟨N,hN,hb,G,D,o,F,hF⟩ := trace_exists he hx hn
  have hu : UnitSet ((P.image G).image F) := fun _ hz => roots_unit hN (hF hz)
  have hi' : i+1<(lines (P.image G)).card := by rwa [o.count]
  refine ⟨N,hN,hb,_,hF,?_,?_,?_⟩
  · rw [card_image_of_injective _ F.injective,card_image_of_injOn o.inj]
  · rw [prod_card,←card_lines,card_lines_affine,o.count]
  rw [←o.gaps i]
  exact adjacent o.new hu hi'

theorem found.direct (h : found n m k N) (hN : 0<N) :
    ∃ P : Finset ℂ,P.card=n ∧ OnEllipse P ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ vacancies P 0=k ∧ FitsOrder P N := by
  obtain ⟨S,hS,rfl,rfl,hv⟩ := h
  have hu : UnitSet S := fun _ ha => roots_unit hN (hS ha)
  obtain ⟨F,hx,hf⟩ := hv.realize hu
  have ho : FitsOrder (S.image F) N := ⟨F.symm,by rwa [image_affine_symm]⟩
  exact ⟨_,card_image_of_injective _ F.injective,ho.ellipse hN,hx,
    by rw [card_lines_affine,card_lines,prod_card],hf,ho⟩

theorem found.realized (h : found n m k N) (hN : 0<N) (hn : 5≤n) :
    ∃ J,J≤N ∧ Realized n m k J := by
  obtain ⟨P,rfl,he,hx,hm,hv,hf⟩ := h.direct hN
  obtain ⟨J,hJ⟩ := hf.least hN hn
  exact ⟨J,hJ.min hN hf,P,rfl,he,hx,hm,hv,hJ⟩

theorem realized_asks (h : Realized n m k N) (hn : 3≤n) : asks n m k := by
  obtain ⟨P,rfl,he,hx,rfl,hv,_⟩ := h
  have hm := n_lower (P:=P) ⟨he.general,hx⟩ hn
  exact ⟨P,0,rfl,he,hx,rfl,by omega,hv⟩

end Turn.Copy

end Directions
