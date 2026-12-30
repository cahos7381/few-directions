module

public import Addenda.Counting.Critical28Scan

/-!
# An integer recursion for the set of all attainable multiplicities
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

variable {e i l : ℕ} {o : Bool}

/-- The optional flag requires the differences of the holes to generate
the ambient cyclic group. Order zero imposes no ambient restriction. -/
def Room (T : Finset ℂ) (n : ℕ) (o : Bool) : Prop :=
  InOrbit T n ∧ (o=true → 2≤n ∧ ∀ z∈proj n T, ∀ i, 0 < i → InOrbit (missingOrbit T n z) i → n ≤ i)

/-- Geometric meaning of an entry in the recursion. -/
structure Entry (T : Finset ℂ) (n : ℕ) (o : Bool) (k p : ℕ) : Prop where
  unit : UnitSet T
  rigid : RigidChoice T
  width : 2*k=T.card+1
  room : Room T n o
  count : (catalogue T).card=p
  positive : 0<p

/-- Only integer conditions occur in these five rules. The last bit records reflection symmetry. The two recursive
rules make a single call with strictly smaller rank and ambient order
less than the current rank. -/
inductive Table : ℕ → Bool → ℕ → ℕ → Bool → Prop
  | single {n : ℕ} {o : Bool} (clear : o=true → 2<n) : Table n o 1 2 true
  | puncture {n k : ℕ} {o : Bool} (big : 2≤k) (fit : 2*k∣n) (clear : o=true → 2*k<n) :
      Table n o k (primitiveCount k) true
  | long {n k : ℕ} {o : Bool} (big : 2≤k) (fit : n=0 ∨ 2*k<n) : Table n o k 2 true
  | run {n e h r p : ℕ} {o f : Bool} (steps : 0<r) (side : 2*e≤h) (group : h∣n)
      (fit : n=0 ∨ (2*r+1)*h<n) (inner : Table h false e p f) :
      Table n o (r*h+e) p false
  | whole {n e h r p : ℕ} {o f : Bool} (steps : 0<r) (side : 2*e<h) (group : (2*r+1)*h∣n)
      (clear : o=true → (2*r+1)*h<n) (inner : Table h true e p f) :
      Table n o (r*h+e) (p*2^r) f

theorem Table.rank {f : Bool} (s : Table n o k p f) : 0<k := by
  induction s <;> omega

theorem Room.clear (s : Room T n true) (ht : UnitSet T) (hp : T.Nonempty) :
    T.card+1<n := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨hn,hf⟩ := s.2 rfl
  have hm := hf (x^n) (in_proj.mpr ⟨_,hx,rfl⟩)
  have he : T⊆Phase.lift n {x^n} := by
    intro y hy
    rw [mem_lift (by omega),mem_singleton]
    exact s.1 _ hy _ hx
  have hu : UnitSet {x^n} := fun _ hz => by
    rw [mem_singleton.mp hz,norm_pow,ht _ hx,one_pow]
  by_contra! hl
  have hd : (missingOrbit T n (x^n)).card≤1 := by
    rw [missingOrbit,card_sdiff_of_subset he,card_lift (by omega) hu,card_singleton,one_mul]
    omega
  have := hm 1 (by decide) (fun _ ha _ hb => by rw [card_le_one_iff.mp hd ha hb])
  omega

theorem Entry.pos (s : Entry T n o k p) : 0<k := by have := s.width;omega

theorem Entry.nonempty (s : Entry T n o k p) : T.Nonempty :=
  card_pos.mp (by have := s.width;omega)


end Critical

end Bands
end Directions
