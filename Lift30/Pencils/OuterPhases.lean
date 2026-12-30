/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.OuterSlack
/-!
# The fan argument for every sample with five occupied phases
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


theorem of_phases (hu : UnitSet P) (hn : 5≤Corona.classes P) :
    ∃ A M B α β, Rows P A M B α β ∧ 3≤Corona.classes M := by
  unfold Corona.classes at *
  have he := card_pos.mp (show 0<P.card by have : (P.image φ).card≤P.card := card_image_le;omega)
  obtain ⟨a,ha,hl⟩ := P.exists_min_image φ he
  obtain ⟨b,hb,hr⟩ := P.exists_max_image φ he
  have hd : φ a<φ b := by
    by_contra! ht
    have hs : P.image φ ⊆ {φ a} := image_subset_iff.mpr fun x hx =>
      mem_singleton.mpr (le_antisymm ((hr x hx).trans ht) (hl x hx))
    have := card_le_card hs
    rw [card_singleton] at this
    omega
  let M := P.filter (fun x => φ a<φ x ∧ φ x<φ b)
  have ho : Rows P (cell P (φ a)) M (cell P (φ b)) (φ a) (φ b) := by
    refine ⟨hu,hd,⟨a,mem_cell.mpr ⟨ha,rfl⟩⟩,⟨b,mem_cell.mpr ⟨hb,rfl⟩⟩,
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
  refine ⟨_,_,_,_,_,ho,?_⟩
  have hi : P.image φ ⊆ insert (φ a) (insert (φ b) (M.image φ)) := by
    refine image_subset_iff.mpr ?_
    intro x hx
    rw [ho.join] at hx
    simp only [mem_union] at hx
    simp only [mem_insert]
    rcases hx with ((h|h)|h)
    · exact .inl (ho.low _ h)
    · exact .inr (.inr (mem_image_of_mem _ h))
    exact .inr (.inl (ho.high _ h))
  have := (card_le_card hi).trans (card_insert_le _ _)
  have := card_insert_le (φ b) (M.image φ)
  omega

theorem Tight.walk_of_phases (o : Tight P A M B α β) (hm : 3≤Corona.classes M) :
    ∃ a b x y, Walk P A M B α β a b x y := by
  unfold Corona.classes at *
  have h₀ := card_pos.mp (show 0<M.card by have : (M.image φ).card≤M.card := card_image_le;omega)
  obtain ⟨a,ha⟩ := o.left
  obtain ⟨b,hb⟩ := o.right
  obtain ⟨x,hx,hl⟩ := M.exists_min_image φ h₀
  obtain ⟨z,hz,hr⟩ := M.exists_max_image φ h₀
  have hc : ¬M⊆cell M (φ x) ∪ cell M (φ z) := by
    intro hs
    have hi : M.image φ ⊆ {φ x,φ z} := by
      refine image_subset_iff.mpr ?_
      intro y hy
      rw [mem_insert,mem_singleton]
      exact (mem_union.mp (hs hy)).imp (fun he => (mem_cell.mp he).2)
        (fun he => (mem_cell.mp he).2)
    have := (card_le_card hi).trans card_le_two
    omega
  obtain ⟨u,hu,ht⟩ := not_subset.mp hc
  simp only [mem_union,mem_cell,hu,true_and,not_or] at ht
  have hi := lt_of_le_of_ne (hl _ hu) (Ne.symm ht.1)
  have hj := lt_of_le_of_ne (hr _ hu) ht.2
  let L := M.filter (fun v => φ x<φ v)
  have hv : u∈L := mem_filter.mpr ⟨hu,hi⟩
  obtain ⟨w,hw,hw'⟩ := L.exists_min_image φ ⟨u,hv⟩
  have h₁ := o.central hx hz (hi.trans hj) hl hr
  obtain ⟨hy,hy'⟩ := mem_cell.mp (o.fix_cell (mul_mem_mul ha hb) h₁
    (mem_cell.mpr ⟨hz,rfl⟩))
  refine ⟨a,b,x,_,o,ha,hb,hx,hy,hl,by rw [hy'];exact hr,
    by rw [hy'];exact hi.trans hj,?_,w,(mem_filter.mp hw).1,(mem_filter.mp hw).2,
    by rw [hy'];exact lt_of_le_of_lt (hw' _ hv) hj,fun _ h h' => hw' _ (mem_filter.mpr ⟨h,h'⟩)⟩
  have hx' := unit_ne (o.unM _ hx)
  have hz' := unit_ne (o.unM _ hz)
  field_simp

end Directions.BandGap.Lift.Drop.Gram.Three
