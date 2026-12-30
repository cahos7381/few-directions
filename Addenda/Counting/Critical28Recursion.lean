module

public import Addenda.Counting.Critical28Shared
public import Addenda.Counting.Corona28RunnerRecursion

/-!
# One common split and exact recursion for the whole family of square roots
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

variable {D : Finset ℂ} {g : ℕ}

/-- A single cut handles all the roots of T. In the full case it is
chosen using the difference group of the missing products. -/
theorem canonical (f : Solution A T) (hr : RigidChoice T)
    (hk : 2≤A.card) (hn : ¬Punctured T A.card) :
    LongRun A ∨ ∃ h, 2≤h ∧ ∃ b, Split A T h b ∧ (∀ B, Solution B T → Low B h) ∧
      (proj h T=layer (proj h T).card (b^2) ∨ Reduced (proj h A)) := by
  rcases first_split f hr hk with r|⟨g,hg,r,b,s⟩
  · rcases r.types f hk with h|⟨q,hq,hm,hs⟩
    · exact .inl h
    have ht : UnitSet T := by rw [←f.labels];exact f.unit.prod f.unit
    have := spread ht hr hk f.width hn (by decide : 0<1) hq
      (by rw [one_proj];exact hs)
    omega
  right
  rcases reduced_choice s.outer s.alone r with he|⟨he,-⟩
  · obtain ⟨D,d,n,h,hc⟩ := s.cavity f hr hg hn he
    obtain ⟨c,t,hf⟩ := hc.shared_split f
    exact ⟨h,hc.span.many hc.many,c,t,fun _ hi => hc.shared hi,.inl hf⟩
  exact ⟨g,hg,b,s,fun _ hi => rigid_low s f he hi,.inr r⟩

theorem Split.smaller (s : Split A T h b) : (slice h A b).card<A.card := by
  have he := s.size
  have hm : 0<((proj h A).card-1)*h := Nat.mul_pos
    (by have := s.low.many;omega) s.low.pos
  omega

theorem recursion (f : Solution A T) (hr : RigidChoice T)
    (hk : 2≤A.card) (hn : ¬Punctured T A.card) :
    LongRun A ∨ ∃ h, 2≤h ∧ ∃ b, Split A T h b ∧
      (catalogue T).card=(catalogue (slice h T (b*b))).card*
        (if proj h T=layer (proj h T).card (b^2) then 2^((proj h A).card-1) else 1) := by
  rcases canonical f hr hk hn with h|⟨h,hh,b,s,hl,hp⟩
  · exact .inl h
  refine .inr ⟨h,hh,b,s,?_⟩
  split
  next he => exact catalogue_full s f hr hh hl he
  next he =>
    rw [mul_one]
    exact catalogue_nonfull s f hr hh hl (hp.resolve_left he) he

theorem LongRun.pair (r : LongRun A) (f : Solution A T)
    (hr : RigidChoice T) (hk : 2≤A.card) : (catalogue T).card=2 := by
  have hu : UnitSet T := by rw [←f.labels];exact f.unit.prod f.unit
  have hs := in_catalogue (X:=A) hu f.odd
  have hsub : {-A,A} ⊆ catalogue T := insert_subset
    ((in_catalogue hu f.odd).mpr f.neg) (singleton_subset_iff.mpr (hs.mpr f))
  have he := card_le_card hsub
  rw [card_pair (solution_rigid hr f).not_neg] at he
  exact le_antisymm (r.few f hk (fun _ hx => (in_catalogue hu f.odd).mp hx)) he

theorem word_one : (primitiveWords 1).card=2 := by
  have hc := reserve (by decide : 0<1)
  rw [show lossBound 1=0 by decide] at hc
  have hs := card_le_card (show primitiveWords 1⊆(roots 1).powerset from filter_subset ..)
  rw [card_powerset,card_roots (by decide : 0<1)] at hs
  omega

theorem single (f : Solution A T) (hr : RigidChoice T) (hk : A.card=1) :
    (catalogue T).card=2 := by
  have hu : UnitSet T := by rw [←f.labels];exact f.unit.prod f.unit
  have hw : T.card=1 := by have := f.width;omega
  have hsub : {-A,A} ⊆ catalogue T := insert_subset
    ((in_catalogue hu f.odd).mpr f.neg) (singleton_subset_iff.mpr ((in_catalogue hu f.odd).mpr f))
  have he := card_le_card hsub
  rw [card_pair (solution_rigid hr f).not_neg] at he
  exact le_antisymm ((catalogue_bound hu).trans (by rw [hw];decide)) he

end Critical

end Bands
end Directions
