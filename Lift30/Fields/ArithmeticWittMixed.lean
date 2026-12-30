/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWittChords

/-!
# A third mixed chord excludes the positive diagonal
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace External
open Chord _root_.Directions.Polar
variable {p : ℂ} {V : Finset ℂ}

namespace Witt
open Reduction
variable {κ : Type} [Field κ] [CharP κ 2] {ρ : Integers →+* κ}
variable {σ : ℂ ≃+* ℂ}
variable {a₀ b₀ c₀ d₁ e₀ v₀ w₀ s₀ t₀ : κ}

namespace Pencil
variable (o : Pencil ρ σ p m)

theorem cross (hx : x∈o.part (-1) 1) :
    Jet ρ σ (delta σ o.D) (o.s^3+quartic o.s (o.v x)) (twiced o.s (o.v x)) := by
  obtain ⟨hx,h₁,h₂⟩ := Fu.mem_cell.mp hx
  obtain ⟨hy,he⟩ := o.involution x hx
  have h := mixed (o.reduced _ hy) (o.reduced _ hx) (o.pos _ hy h₂) (o.neg _ hx h₁)
  have hs := o.sum _ hy
  have ht := o.scalar _ hy
  rw [he] at hs ht
  rwa [hs,ht] at h

theorem common (hx : x∈o.part (-1) 1) :
    ∃ t : κ, (∀ y∈o.part 1 1, o.v y*o.v (partner p y)=t) ∧
      ∀ y∈o.part (-1) 1, quartic o.s (o.v y)=(o.s+1)*t ∧
        cubic o.s t (o.v y)=cubic o.s t (o.v x) := by
  let t := quartic o.s (o.v x)/(o.s+1)
  have h := o.cross hx
  have ht : quartic o.s (o.v x)=(o.s+1)*t := (mul_div_cancel₀ _ o.s_one).symm
  refine ⟨t,?_,?_⟩
  · intro y hy
    exact mul_left_cancel₀ o.s_one ((add_left_cancel ((o.first hy).unique h.value)).trans ht)
  intro y hy
  have k := o.cross hy
  have hk := (add_left_cancel (k.value.unique h.value)).trans ht
  exact ⟨hk,reduce o.s_ne o.s_one hk ht (k.change.unique h.change)⟩

theorem triple (hn : 2<(o.part (-1) 1).card) :
    (o.part 1 1).card=0 ∧ (o.part (-1) 1).card=3 := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hn
  obtain ⟨t,ht,h⟩ := o.common hx
  have hi {x y : ℂ} (hx : x∈o.part (-1) 1) (hy : y∈o.part (-1) 1) (hne : x≠y) : o.v x≠o.v y :=
    fun e => hne (o.inj (Fu.mem_cell.mp hx).1 (Fu.mem_cell.mp hy).1 e)
  have h₁ := hi hx hy hxy
  have h₂ := hi hx hz hxz
  have h₃ := hi hy hz hyz
  have he := (h y hy).2.symm
  have hf := (h z hz).2.symm
  have hu := exclude_three h₁ h₂ h₃ ((h x hx).1.trans (h y hy).1.symm)
    ((h x hx).1.trans (h z hz).1.symm) he hf
  constructor
  · by_contra! hc
    obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hc)
    have hp := ht v hv
    have hv' := (Fu.mem_cell.mp hv).1
    have hw := (o.involution v hv').1
    rcases hu with ht|ht
    · exact mul_ne_zero (o.nonzero _ hv') (o.nonzero _ hw) (hp.trans ht)
    have hs := o.sum v hv'
    have hq := mul_ne_zero (sub_ne_zero.mpr (o.avoid _ hv')) (sub_ne_zero.mpr (o.avoid _ hw))
    apply hq
    grind
  have hs : o.part (-1) 1⊆{x,y,z} := by
    intro v hv
    simp only [mem_insert,mem_singleton]
    by_cases hvx : x=v
    · exact .inl hvx.symm
    by_cases hvy : y=v
    · exact .inr (.inl hvy.symm)
    have hvz := cubic_three_unique o.s_one h₁ h₂ h₃ (hi hx hv hvx) (hi hy hv hvy)
      he hf (h v hv).2.symm
    exact .inr (.inr (o.inj (Fu.mem_cell.mp hv).1 (Fu.mem_cell.mp hz).1 hvz.symm))
  have := card_le_card hs
  have := card_insert_le x {y,z}
  have := card_le_two (a:=y) (b:=z)
  omega

theorem bound : o.U.card≤8 := by
  have := o.bounds
  have := o.split
  have := o.symm 1 (-1)
  by_cases hc : 2<(o.part (-1) 1).card
  · have := o.triple hc
    omega
  omega

end Pencil

end Witt

end External

end Directions.BandGap.Lift.Drop.Gram.Window
