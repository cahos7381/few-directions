/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.ProjectionBoards

/-!
# Unrefined cuts and triangle-free endpoints
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.SpanCount

open Wiring Wiring.Sectors Observers Rank.Projection
variable {P X A Y U V W : Finset ℂ} {x y z p q : ℂ}
  {B D i j t r s K H L M k u : ℕ} {e f : ℂ × ℂ} {G : Finset (ℂ × ℂ)}

theorem order (hp : Clean P) (hx : x ∈ P) (hy : y ∈ P) :
    place P i x < place P i y ↔ precedes P i x y :=
  Int.ofNat_lt.trans (Ungar.sep.iff hp.sep hx hy)

theorem order_inj (hp : Clean P) (i : ℕ) : Set.InjOn (place P i) ↑P :=
  fun _ hx _ hy he => (Ungar.sep.board hp.sep i).inj hx hy (Int.ofNat_inj.mp he)

theorem slot_range (hp : Clean P) (i : ℕ) (hx : x ∈ P) :
    0 ≤ place P i x ∧ place P i x < P.card :=
  ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr ((Ungar.sep.board hp.sep i).bound _ hx)⟩

theorem meets_iff (hp : Clean P) (hx : x ∈ P) (hy : y ∈ P) (hij : i ≤ j) :
    meeting P i j x y ↔ place P i x < place P i y ∧ place P j y < place P j x := by
  rw [order hp hx hy,order hp hy hx]
  unfold precedes meeting
  rw [tick_symm P y x]
  constructor
  · rintro ⟨h,h',h''⟩
    exact ⟨Or.inl ⟨h,h'⟩,Or.inr ⟨h,h''⟩⟩
  rintro ⟨⟨h,h'⟩|⟨h,h'⟩,⟨g,g'⟩|⟨g,g'⟩⟩
  · exact False.elim (h.not_ge g.le)
  · exact ⟨h,h',g'⟩
  · omega
  exact False.elim (h.not_ge g.le)

def Link (P : Finset ℂ) (i j : ℕ) (x y : ℂ) : Prop :=
  x ≠ y ∧ i ≤ tick P x y ∧ tick P x y < j

theorem Link.symm (h : Link P i j x y) : Link P i j y x :=
  ⟨h.1.symm,by rw [tick_symm];exact h.2⟩

theorem link (h : meeting P i j x y) : Link P i j x y :=
  ⟨ne_of_apply_ne _ h.1.ne,h.2⟩

def Clear (P : Finset ℂ) (i j : ℕ) (x : ℂ) : Prop :=
  ∀ y ∈ P, ∀ z ∈ P, Link P i j x y → Link P i j x z → ¬ Link P i j y z

structure Pair (P : Finset ℂ) (i j : ℕ) (e : ℂ × ℂ) : Prop where
  left : e.1 ∈ P
  right : e.2 ∈ P
  cross : meeting P i j e.1 e.2
  first : Clear P i j e.1
  second : Clear P i j e.2

theorem Pair.ordered (h : Pair P i j e) (hp : Clean P) :
    place P i e.1 < place P i e.2 ∧ place P j e.2 < place P j e.1 :=
  (meets_iff hp h.left h.right (h.cross.2.1.trans h.cross.2.2.le)).mp h.cross

theorem Pair.left_order (h : Pair P i j e) (hp : Clean P) (h' : Pair P i j f)
    (hi : place P i e.1 ≤ place P i f.1) : place P j e.1 ≤ place P j f.1 := by
  by_contra! hh
  have hlt := hi.lt_of_ne fun he => hh.ne (congrArg _ (order_inj hp i h.left h'.left he).symm)
  have hij := h.cross.2.1.trans h.cross.2.2.le
  have he := (meets_iff hp h.left h'.left hij).mpr ⟨hlt,hh⟩
  have hf := (meets_iff hp h.left h'.right hij).mpr
    ⟨hlt.trans (h'.ordered hp).1,(h'.ordered hp).2.trans hh⟩
  exact h.first _ h'.left _ h'.right (link he) (link hf) (link h'.cross)

theorem Clear.neighbors (hx : Clear P i j x) (ha : A ⊆ P)
    (h : ∀ y ∈ A, Link P i j x y) : still P A i j := by
  intro y hy z hz hn he
  exact hx _ (ha hy) _ (ha hz) (h y hy) (h z hz) ⟨hn,he⟩

end Directions.BandGap.Lift.SpanCount
