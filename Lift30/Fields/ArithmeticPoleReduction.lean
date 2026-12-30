/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticPoleCount

/-!
# Every off-conic alternative reduces to at most ten holes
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

theorem shape_of (hg : General P) (hn : 64≤P.card) (hm : (codes P).card≤2*P.card)
    (ho : Outlying P p h) :
    ∃ d : Bool, P=cloud (onCircle P) p d ∧ Shape h (onCircle P) p d := by
  have hs : onCircle P⊆P := filter_subset ..
  have hu : UnitSet (onCircle P) := onCircle_unit _
  have := ho.size_zero
  have hz : 0∉P := by
    intro hz
    have := Filling.centre_many hg ho.mem hz ho.nz ho.off hs ho.pos ho.regular ho.size (by omega)
    omega
  have hp : ∀ x∈P, x∈onCircle P ∨ x=p ∨ x= -p := by
    intro x hx
    by_cases h : x∈onCircle P
    · exact .inl h
    have h' := ho.other (mem_sdiff.mpr ⟨hx,h⟩)
    simp only [mem_insert,mem_singleton] at h'
    exact .inr (h'.resolve_left (fun he => hz (he ▸ hx)))
  have hc := safe_of_general hg hs ho.mem ho.off hu
  by_cases he : -p∈P
  · have hev : Even h := by
      by_contra ht
      have := Filling.odd_many hg ho.mem he ho.nz ho.off hs
        (Nat.not_even_iff_odd.mp ht) ho.regular ho.size (by omega)
      omega
    have ho' : ‖-p‖≠1 := by rw [norm_neg];exact ho.off
    refine ⟨true,?_,ho.pos,ho.regular.sub,ho.regular.dense,ho.nz,ho.off,hc,fun _ =>
      ⟨hev,safe_of_general hg hs he ho' hu,?_⟩⟩
    · refine Subset.antisymm ?_ (insert_subset he (insert_subset ho.mem hs))
      intro x hx
      simp only [cloud,ite_true,mem_insert]
      have := hp x hx
      tauto
    intro x hx
    have hi := axis_distinct hg he (by rw [neg_neg];exact ho.mem) (neg_ne_zero.mpr ho.nz)
      (hs hx) (hu _ hx) ho'
    rwa [code_neg] at hi
  refine ⟨false,?_,ho.pos,ho.regular.sub,ho.regular.dense,ho.nz,ho.off,hc,by simp⟩
  refine Subset.antisymm ?_ (insert_subset ho.mem hs)
  intro x hx
  rcases hp x hx with ha|h|h
  · exact mem_insert_of_mem ha
  · exact mem_insert.mpr (.inl h)
  exact (he (h ▸ hx)).elim

def Balance (h : ℕ) (A : Finset ℂ) (p : ℂ) (d : Bool) (s : ℕ) : Prop :=
  (Directions.roots h\A).card+s+extra h p d≤(if d then 10 else 9) ∧
  (Directions.roots h\A).card+((rim A d).card-A.card)+extra h p d+s=
    (rim A d∩Fu.ends h p).card+2*(if d then 2 else 1)

theorem Shape.balance (o : Shape h A p d₀) :
    (codes (cloud A p d₀)).card+s=2*(cloud A p d₀).card ↔ Balance h A p d₀ s := by
  have hr := card_le_card (rim_sub (A:=A) (d₀:=d₀))
  have hc := o.count
  have hj := o.card
  have hh := card_sdiff_add_card_eq_card o.sub
  rw [card_roots o.pos] at hh
  exact ⟨fun h => ⟨o.holes h,by omega⟩,fun ⟨_,h⟩ => by omega⟩

theorem reduce (hg : General P) (hn : 64≤P.card) (hm : (codes P).card+s=2*P.card)
    (ho : Outlying P p h) :
    ∃ d : Bool, P=cloud (onCircle P) p d ∧ Shape h (onCircle P) p d ∧ Balance h (onCircle P) p d s := by
  obtain ⟨d,he,o⟩ := shape_of hg hn (by omega) ho
  exact ⟨d,he,o,o.balance.mp (by rwa [←he])⟩

end External

end Directions.BandGap.Lift.Drop.Gram.Window
