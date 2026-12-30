module

public import Lift30.Background.Orders.Corona28Full

/-!
# One common orbit order for every rational-angle class

As soon as there are two classes and |PP| < 2|P| all phase classes
lie in single cosets of one and the same finite subgroup. The sizes
of any two distinct classes exceed that common order in total.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P A B : Finset ℂ} {h k : ℕ} {x y s q : ℝ} {a b : ℂ}

/-- Common finite orbit order and pairwise density of all distinct classes. -/
structure Common (P : Finset ℂ) (h : ℕ) : Prop where
  unit : UnitSet P
  pos : 0<h
  width : 2≤classes P
  small : (P*P).card<2*P.card
  orbit : ∀ x∈P.image phase, InOrbit (cell P x) h
  dense : ∀ x∈P.image phase, ∀ y∈P.image phase, x≠y → h<(cell P x).card+(cell P y).card

theorem good_cell (hu : UnitSet P) (hm : (P*P).card < 2*P.card)
    (ht : 2≤classes P) (hs : s∈P.image phase) :
    ∃ q∈P.image phase, 2*(cell P s * cell P q).card <
      2*(cell P q).card+(cell P s).card := by
  obtain ⟨x,hx,hx'⟩ := exists_mem_ne (s:=P.image phase) ht s
  by_contra! hn
  have h₀ := hn x hx
  have h₁ := hn s hs
  have h₂ := strip_pair hu hm hs hx'
  omega

theorem common_from_good (hu : UnitSet P) (hm : (P*P).card < 2*P.card)
    (ht : 2≤classes P) (hs : s∈P.image phase)
    (hmax : ∀ x∈P.image phase, (cell P x).card≤(cell P s).card)
    (hq : q∈P.image phase) (hg : 2*(cell P s * cell P q).card < 2*(cell P q).card+(cell P s).card) :
    ∃ h:ℕ, Common P h := by
  have hs' := cell_nonempty.mpr hs
  have hq' := cell_nonempty.mpr hq
  have hw := card_pos.mpr hs'
  obtain ⟨h,hw',hc,ho⟩ := mixed (cell_unit hu s) (cell_unit hu q) hs' hq' hg
  have hh : 0<h := hw.trans_le hw'
  have hm' : ∀ x∈P.image phase,
      (cell P s * cell P x).card < 2*(cell P s).card ∧ h<(cell P s).card+(cell P x).card := by
    intro x hx
    have hq'' := hmax q hq
    have hx'' := hmax x hx
    by_cases he : x=q
    · subst x
      omega
    have he' := strip_pair hu hm hs he
    have h₁ := left_size (cell_unit hu s) hs' (cell P q)
    have h₂ := right_size (cell_unit hu x) (cell_nonempty.mpr hx) (cell P s)
    omega
  have hcell : ∀ x∈P.image phase, InOrbit (cell P x) h := fun x hx =>
    ho.spread (cell_unit hu _) (cell_unit hu _) (hm' x hx).1
  have hf : ∀ x∈P.image phase, (cell P s * cell P x).card = h := fun x hx =>
    ho.full_card (hcell x hx) (cell_unit hu s) (cell_unit hu x) hh hs'
      (cell_nonempty.mpr hx) (hm' x hx).2
  refine ⟨h,hu,hh,ht,hm,hcell,?_⟩
  intro x hx y hy hn
  have he := strip_pair hu hm hs hn
  rw [hf _ hx,hf _ hy] at he
  omega

theorem common (hu : UnitSet P) (hm : (P*P).card < 2*P.card)
    (ht : 2≤classes P) : ∃ h:ℕ, Common P h := by
  have hn : (P.image phase).Nonempty := card_pos.mp (by unfold classes at ht;omega)
  obtain ⟨s,hs,hmax⟩ := exists_max_image (P.image phase) (fun x => (cell P x).card) hn
  obtain ⟨q,hq,hg⟩ := good_cell hu hm ht hs
  exact common_from_good hu hm ht hs hmax hq hg

namespace Common

variable (o : Common P h)
include o

theorem big (hx : x∈P.image phase) : (cell P x).card≤h :=
  (o.orbit x hx).card o.pos (cell_unit o.unit _)

theorem mixed_full (hx : x∈P.image phase) (hy : y∈P.image phase) (hne : x≠y) :
    (cell P x * cell P y).card=h :=
  (o.orbit x hx).full_card (o.orbit y hy) (cell_unit o.unit _) (cell_unit o.unit _)
    o.pos (cell_nonempty.mpr hx) (cell_nonempty.mpr hy) (o.dense x hx y hy hne)

theorem eq_iff (ha : a∈P) (hb : b∈P) : a^h=b^h ↔ phase a=phase b := by
  constructor
  · intro he
    exact (phase_eq (o.unit _ ha) (o.unit _ hb)).mpr ⟨_,o.pos,he⟩
  intro he
  exact o.orbit _ (mem_image_of_mem phase hb) _ (mem_cell.mpr ⟨ha,he⟩)
    _ (mem_cell.mpr ⟨hb,rfl⟩)

end Common

end Directions.Corona
