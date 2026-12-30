/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdCharacter
/-!
# The two possible layer sizes in a transferred open conic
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
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ}
local notation "φ" => Corona.phase


theorem Thin.cap (t : Thin P 2) (hx : x∈P) : (cell P (φ x)).card≤2 := by
  have hi := card_le_card (t.at_point hx)
  rwa [card_layer t.pos (unit_ne (t.unit _ hx))] at hi

theorem Thin.small_layer (t : Thin P 2) (hs : A⊆P) (hn : A.Nonempty)
    (he : ∀ x∈A,φ x=α) : A.card≤2 := by
  obtain ⟨x,hx⟩ := hn
  exact (card_le_card (show A⊆cell P (φ x) from fun _ hy =>
    mem_cell.mpr ⟨hs hy,(he _ hy).trans (he _ hx).symm⟩)).trans (t.cap (hs hx))

theorem Thin.pair (t : Thin P 2) (hs : A⊆P) (ha : a∈A)
    (he : ∀ x∈A,φ x=α) (hn : A.card=2) : -a∈A := by
  have hu := unit_ne (t.unit _ (hs ha))
  have hv : A⊆cell P (φ a) := fun _ hy =>
    mem_cell.mpr ⟨hs hy,(he _ hy).trans (he _ ha).symm⟩
  have ht := eq_of_subset_of_card_le (hv.trans (t.at_point (hs ha)))
    (by rw [card_layer t.pos hu,hn])
  rw [ht,mem_layer t.pos hu,neg_sq]

theorem lower_two (t : Thin P 2) (hn : 25≤P.card) (ho : Odd P.card) :
    2*P.card≤(products P).card+3 := by
  obtain ⟨A,M,B,α,β,o,_⟩ := of_thin t hn
  have h₁ := card_pos.mpr o.left
  have h₂ := card_pos.mpr o.right
  have h₃ := t.small_layer o.subA o.left o.low
  have h₄ := t.small_layer o.subB o.right o.high
  have h₅ := small_two o.unA
  have h₆ := small_two o.unB
  have h₇ := card_le_card o.fan_sub
  have h₈ := o.fan_card
  have h₉ := o.card
  have h₁₀ := o.left_le
  have h₁₁ := o.right_le
  have h₁₂ := o.cross_le
  by_contra! h
  have ha : Symmetric A := fun _ hx => t.pair o.subA hx o.low (by omega)
  have he := paired_even (unit_product o.unA o.unM) (paired_product ha)
  rw [Nat.even_iff] at he
  rw [Nat.odd_iff] at ho
  omega

theorem border_two (o : Border P a g h k) (t : Thin P 2) : h=1 ∨ h=2 := by
  have hk := o.length
  have hv := t.small_layer (o.full 1 (by omega) (by omega))
    (show (Directions.layer h (a*g^1)).Nonempty from
      ⟨_,(mem_layer o.frame.pos (unit_ne (o.frame.coord_unit _))).mpr rfl⟩)
    (fun _ hx => layer_phase o.frame.pos (o.frame.coord_unit _) hx)
  rw [card_layer o.frame.pos (unit_ne (o.frame.coord_unit _))] at hv
  have := o.frame.pos
  omega

theorem shape_two (t : Thin P 2) (hn : 25≤P.card) (ho : Odd P.card)
    (hm : (products P).card+3≤2*P.card) :
    ∃ a g h k, Border P a g h k ∧
      (h=1 ∨ (h=2 ∧ (tip P a h).card+(tip P (a*g^(k+1)) h).card=3)) := by
  have hc := le_antisymm hm (lower_two t hn ho)
  rw [prod_card] at hc
  obtain ⟨a,g,h,k,o⟩ := cover t hn ho hc
  have hs := border_two o t
  have hi := (o.iff ho (by omega)).mp hc
  exact ⟨_,_,_,_,o,by unfold Allowed at hi;omega⟩

def picture (P : Finset ℂ) (f : ℝ → ℂ) := P.image (fun z => f z.re)

theorem transfer (f : ℝ → ℂ) (L : ℂ → ℂ) (hu : ∀ x, ‖f x‖=1)
    (he : ∀ x∈P, ∀ y∈P, x≠y → L (code (x-y))=f x.re*f y.re) :
    products (picture P f) ⊆ (codes P).image L := by
  have hv : UnitSet (picture P f) := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact hu _
  intro z hz
  obtain ⟨a,ha,b,hb,hne,rfl⟩ := (mem_products hv).mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have hn : x≠y := by rintro rfl;contradiction
  exact mem_image.mpr ⟨_,code_sub_mem hx hy hn,he x hx y hy hn⟩

theorem from_picture (t : Thin (picture P f) 2) (hn : 25≤P.card) (ho : Odd P.card)
    (hm : (codes P).card+3=2*P.card) (hp : (picture P f).card=P.card)
    (hc : (products (picture P f)).card≤(codes P).card) :
    ∃ a g h k, Border (picture P f) a g h k ∧
      (h=1 ∨ (h=2 ∧ (tip (picture P f) a h).card+
        (tip (picture P f) (a*g^(k+1)) h).card=3)) :=
  shape_two t (by omega) (by rwa [hp]) (by omega)

end Directions.BandGap.Lift.Drop.Gram.Three
