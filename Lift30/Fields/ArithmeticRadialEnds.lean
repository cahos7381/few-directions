/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticRadialOrbit

/-!
# An endpoint estimate with a variable excess above twice the size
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



theorem rows_multi (hu : UnitSet P) (hn : 2≤Corona.classes P) :
    ∃ A M B α β, Rows P A M B α β := by
  unfold Corona.classes at *
  have h₀ := card_pos.mp (show 0<P.card by have : (P.image φ).card≤P.card := card_image_le;omega)
  obtain ⟨a,ha,hl⟩ := P.exists_min_image φ h₀
  obtain ⟨b,hb,hr⟩ := P.exists_max_image φ h₀
  have hd : φ a<φ b := by
    by_contra! ht
    have hs : P.image φ ⊆ {φ a} := image_subset_iff.mpr fun x hx =>
      mem_singleton.mpr (le_antisymm ((hr x hx).trans ht) (hl x hx))
    have := card_le_card hs
    rw [card_singleton] at this
    omega
  let M := P.filter (fun x => φ a<φ x ∧ φ x<φ b)
  refine ⟨cell P (φ a),M,cell P (φ b),φ a,φ b,hu,hd,
    ⟨a,mem_cell.mpr ⟨ha,rfl⟩⟩,⟨b,mem_cell.mpr ⟨hb,rfl⟩⟩,
    fun _ hx => (mem_cell.mp hx).2,fun _ hx => (mem_filter.mp hx).2,
    fun _ hx => (mem_cell.mp hx).2,?_⟩
  ext x
  simp only [M,mem_cell,mem_union,mem_filter]
  constructor
  · intro hx
    rcases (hl x hx).eq_or_lt with h|h
    · exact .inl (.inl ⟨hx,h.symm⟩)
    rcases (hr x hx).eq_or_lt with e|e
    · exact .inr ⟨hx,e⟩
    exact .inl (.inr ⟨hx,h,e⟩)
  rintro ((h|h)|h) <;> exact h.1

theorem row_cost (o : Rows P A M B α β) :
    (halo A).card+(halo B).card+(A*B).card+2*M.card≤(halo P).card := by
  have := card_le_card o.with_centre
  have := o.combined
  have := extras_count A
  have := extras_count B
  have := o.left_le
  have := o.right_le
  have := card_le_card o.fan_sub
  have := o.fan_card
  omega

theorem ends_cost (o : Rows P A M B α β) (hp : AntipodeFree P) :
    8*P.card + A.card + B.card ≤ 4*(halo P).card+8 := by
  obtain ⟨h,e⟩ := end_period o.unA o.unB o.left o.right
  have ha : AntipodeFree A := fun _ hx hy => hp _ (o.subA hx) (o.subA hy)
  have hb : AntipodeFree B := fun _ hx hy => hp _ (o.subB hx) (o.subB hy)
  have := single_cost o.unA ha o.left o.low
  have := single_cost o.unB hb o.right o.high
  have := o.card
  have := row_cost o
  have := e.kneser
  have := card_le_card (fill_sub e.pos A)
  have := card_le_card (fill_sub e.pos B)
  by_cases hc : A.card+B.card≤(A*B).card
  · omega
  have ho : Odd h := by
    by_contra! ht
    have := free_even o.unA ha o.left e.pos ht
    have := free_even o.unB hb o.right e.pos ht
    omega
  have := free_radius o.unA ha o.left e.pos ho (by omega)
  have := free_radius o.unB hb o.right e.pos ho (by omega)
  omega

theorem last_bound (o : Rows P A M B α β) (hp : AntipodeFree P) :
    5*P.card < 2*(halo P).card+3*B.card+14 := by
  obtain ⟨a,ha⟩ := o.left
  obtain ⟨b,hb⟩ := o.right
  have hs : Span P a b := by
    refine ⟨o.unit,o.subA ha,o.subB hb,?_,?_⟩
    · rw [o.low _ ha,o.high _ hb];exact o.less
    intro x hx
    rw [o.low _ ha,o.high _ hb]
    exact ⟨(o.first_only hx).1,(o.last_only hx).1⟩
  have ht : cell P (φ b)⊆B := fun x hx =>
    (o.last_only (mem_cell.mp hx).1).2 ((mem_cell.mp hx).2.trans (o.high _ hb))
  have h := hs.centre hp
  rw [←halo_count o.unit] at h
  have := card_le_card ht
  omega

end Directions.BandGap.Lift.Drop.Gram.Window
