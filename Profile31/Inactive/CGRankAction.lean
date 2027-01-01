/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Inactive.CGRankCube

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Abelian actions and simultaneous word costs. -/

namespace ComplexGap

namespace Rank

variable {S : Finset Chart} {G : Type*} [AddCommGroup G] {D E : Finset G}
  {A : Finset ℂ} {e n c : ℕ} {f g : ℂ → ℂ}

/-- A map available at bounded cost from the template. -/
def Available (S : Finset Chart) (f : ℂ → ℂ) :=
  ∃ c : ℕ, ∀ (A : Finset ℂ) (e : ℕ), (∀ z∈S, Near A e (act z)) → Near A (c*e) f

theorem Available.id (S : Finset Chart) : Available S id :=
  ⟨0,fun A _ _ => by rw [zero_mul];exact Near.refl A⟩

theorem Available.of_mem {z : Chart} (h : z∈S) : Available S (act z) :=
  ⟨1,fun _ _ he => by rw [one_mul];exact he z h⟩

theorem Available.comp (hf : Available S f) (hg : Available S g) : Available S (f ∘ g) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨u+v,fun A e he => by rw [add_mul];exact (hu A e he).comp (hv A e he)⟩

/-- A lattice model. The free action counts short distinct words for the lower bound.
The finite family of parametrizations supplies boxes for the upper bound. -/
structure Model (S : Finset Chart) (D : Finset G) where
  center : ℂ
  move : G → ℂ → ℂ
  zero : move 0 = id
  add : ∀ g h, move (g+h) = move g ∘ move h
  free : ∀ x, x ≠ center → Function.Injective (fun g => move g x)
  cheap : ∀ g∈D, Available S (move g)
  labels : Finset ℂ
  draw : ℂ → G → ℂ
  chart : ∃ u∈labels, Function.Injective (draw u)
  cover : ∀ z∈S, ∀ u∈labels, ∃ v∈labels, ∃ t∈D, ∀ g,
    act z (draw u g) = draw v (g+t)

namespace Model

variable (M : Model S D)

theorem uniform (h : E⊆D) :
    ∃ c : ℕ, ∀ g∈E, ∀ (A : Finset ℂ) (e : ℕ), (∀ z∈S, Near A e (act z)) →
      Near A (c*e) (M.move g) := by
  let P (g : G) (c : ℕ) := ∀ (A : Finset ℂ) (e : ℕ), (∀ z∈S, Near A e (act z)) →
    Near A (c*e) (M.move g)
  refine bound_over E P (fun g hg => M.cheap _ (h hg)) ?_
  intro g u v huv hu A e he
  exact (hu A e he).mono (Nat.mul_le_mul_right _ huv)

theorem move_nat (g : G) (m : ℕ) : M.move (m • g) = (M.move g)^[m] := by
  induction m with
  | zero => rw [zero_smul,M.zero];rfl
  | succ m ih => rw [succ_nsmul,M.add,ih,Function.iterate_succ]

theorem inverse (g : G) : Function.LeftInverse (M.move (-g)) (M.move g) := by
  intro x
  change (M.move (-g) ∘ M.move g) x = x
  rw [←M.add,neg_add_cancel,M.zero]
  rfl

theorem move_bound {g : G} (h : Near A e (M.move g)) (a : ℤ) :
    Near A (a.natAbs*e) (M.move (a • g)) := by
  have hu : Near A (a.natAbs*e) (M.move (a.natAbs • g)) := by
    rw [M.move_nat]
    exact h.pow _
  rcases Int.natAbs_eq_iff.mp (show a.natAbs=a.natAbs from rfl) with he|he
  · have he' : a • g = a.natAbs • g := by
      rw [←natCast_zsmul g a.natAbs,←he]
    rwa [he']
  have he' : a • g = -(a.natAbs • g) := by
    rw [←natCast_zsmul g a.natAbs,←neg_smul,←he]
  rw [he']
  apply hu.inv (M.inverse _)
  intro x
  change (M.move (a.natAbs • g) ∘ M.move (-(a.natAbs • g))) x = x
  rw [←M.add,add_neg_cancel,M.zero]
  rfl

theorem move_sum {ι : Type*} (I : Finset ι) (f : ι → G)
    (h : ∀ i∈I, Near A e (M.move (f i))) :
    Near A (I.card*e) (M.move (∑ i∈I, f i)) := by
  induction I using Finset.induction_on with
  | empty => simpa [M.zero] using Near.refl A
  | @insert i I hi ih =>
    rw [sum_insert hi,M.add,card_insert_of_notMem hi,add_mul,one_mul,add_comm]
    exact (h i (mem_insert_self _ _)).comp (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem move_cube (h : ∀ g∈E, Near A e (M.move g)) {a : E → ℤ} (ha : a ∈ cube E n) :
    Near A (E.card*(n*e)) (M.move (value E a)) := by
  rw [←Fintype.card_coe E,←card_univ]
  unfold value
  apply M.move_sum
  intro i _
  have hu := cube_mem.mp ha i
  exact (M.move_bound (h i i.property) (a i)).mono (Nat.mul_le_mul_right _ (by omega))

end Model

end Rank

end ComplexGap

end Directions.Critical
