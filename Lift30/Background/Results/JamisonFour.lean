module

public import Lift30.Background.Orders.CoronaFirst

/-!
# The exact critical spectrum, the first containing order and a Mersenne prime criterion

Related work: Wang (arXiv:2612.06900, Prop. 2.1) and the public cyclic
restricted doubling proof by wispiANt (lean-proofs/cyclic-restricted-doubling).
The latter studies the minimum in a given ambient cyclic group. We use the
projection and reflection ideas to classify *least* orders with a prescribed
number of directions. See notes/ellipse-four.md for scope and references.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.Critical

/-- All least orders for exactly 2n−4 directions, including the trivial one. -/
theorem jamison_four_orders (hn : 5≤n) :
    (∃ P : Finset ℂ, P.card=n ∧ (lines P).card=2*n-4 ∧ ExactOrder P N) ↔
      Critical.Feasible n N := by
  constructor
  · rintro ⟨P,rfl,hm,he⟩
    exact Critical.necessary hn (by omega) he
  intro h
  obtain ⟨P,hp,hm,he⟩ := sufficient hn h
  exact ⟨P,hp,by omega,he⟩

/-- The universal statement quantifies over arbitrary ellipses, without assuming
that the normalized points are roots of unity. -/
theorem jamison_four_rigid (hn : 5≤n) :
    (∀ P : Finset ℂ, P.card=n → OnEllipse P → (lines P).card=2*n-4 →
      FitsOrder P (2*n-4)) ↔ (∃ a : ℕ, n-1=2^a) ∧ Nat.Prime (n-2) := by
  constructor
  · intro hs
    by_contra hc
    obtain ⟨hl,⟨P,hp,hm,he⟩,-⟩ := Critical.first hn hc
    exact hl.not_ge (he.min (by omega) (hs P hp (he.fits.ellipse he.1) (by omega)))
  rintro hc P hp he hm
  subst n
  rw [←hm]
  exact Critical.rigid he hn (by omega) hc

theorem jamison_four_first (hn : 5≤n) (hc : ¬MersenneCase n) :
    IsLeast {N : ℕ | 2*n-4<N ∧
      ∃ P : Finset ℂ, P.card=n ∧ (lines P).card=2*n-4 ∧ ExactOrder P N} (firstOrder n) := by
  obtain ⟨hl,⟨P,hp,hm,he⟩,hf⟩ := Critical.first hn hc
  exact ⟨⟨hl,P,hp,by omega,he⟩,fun _ h => hf _ h.1 ((jamison_four_orders hn).mp h.2)⟩

theorem jamison_four_near (hn : 5≤n) :
    (∃ P : Finset ℂ, P.card=n ∧ (lines P).card=2*n-4 ∧ ExactOrder P (2*n-2)) ↔
      ¬∃ a : ℕ, n-1=2^a :=
  (jamison_four_orders hn).trans (near hn)

theorem jamison_four_seven :
    (∃ P : Finset ℂ, P.card=7 ∧ (lines P).card=10 ∧ ExactOrder P N) ↔
      N=10 ∨ N=12 :=
  (jamison_four_orders (by decide : 5≤7)).trans seven

/-- The two missing labels, and a common coset for every deletion when h>2. -/
theorem jamison_four_missing {A : Finset ℂˣ} (hu : UnitSet (coords A))
    (hm : (restricted A).card+4=2*A.card) (he : (missing A).Nonempty) :
    let H := (A*A).mulStabilizer
    (missing A).card=2 ∧ Even H.card ∧ (A*A).card+2=2*A.card ∧
    (∀ x∈A, x*x∈missing A → A ∪ translate x H=A*H ∧
      2*(fibre A H x).card=H.card+2) ∧
    (2<H.card → ∀ a∈missing A, ∀ b∈missing A, a≠b →
      b/a∈H ∧ Odd (orderOf (b/a)) ∧ 1<orderOf (b/a) ∧ orderOf (b/a)∣H.card) := by
  have s := (show EdgeCase A from ⟨hu,hm,he⟩).shell
  exact ⟨s.two,s.even,s.size_full,fun _ hx hp => ⟨s.union hx hp,s.narrow hx hp⟩,
    fun hh _ ha _ hb => s.exceptional_ratio hh ha hb⟩

end Directions
