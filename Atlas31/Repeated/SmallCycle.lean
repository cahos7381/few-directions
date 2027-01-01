/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Repeated.SmallRate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

/-- The lengths of three rays and the coordinates of the third primitive
in a frame given by the first two. The latter two lengths coincide. -/
def TripleForm (C : IndexedSpokes) (m n : ℕ) (r t : ℝ) : Prop :=
  C.s = 3 ∧ ∃ i : ℤ, C.d i = m ∧ C.d (i+1) = n ∧ C.d (i+2) = n ∧
    C.p (i+2) = (-r) • C.p i + t • C.p (i+1)

/-- Four double rays in a frame chosen at an appropriate cyclic shift. -/
def QuadForm (C : IndexedSpokes) (a b : ℝ) : Prop :=
  C.s = 4 ∧ (∀ j : ℤ, C.d j = 2) ∧ ∃ i : ℤ,
    C.p (i+2) = -C.p i + a • C.p (i+1) ∧
    C.p (i+3) = -C.p (i+1) + b • C.p (i+2)

/-- Five triple rays with a common recurrence. -/
def PentaForm (C : IndexedSpokes) (q : ℝ) : Prop :=
  C.s = 5 ∧ (∀ i : ℤ, C.d i = 3) ∧
    ∀ i : ℤ, C.p (i+2) = -C.p i + q • C.p (i+1)

def GoldenTriples (C : IndexedSpokes) (q : ℝ) : Prop :=
  C.TripleForm 2 2 1 1 ∨ C.TripleForm 3 2 1 1 ∨
  C.TripleForm 2 3 1 1 ∨ C.TripleForm 3 3 1 1 ∨
  C.TripleForm 3 2 q 1 ∨ C.TripleForm 4 2 q 1 ∨ C.TripleForm 2 3 q⁻¹ 1

/-- Twelve alternatives for a fan with at least three central lines and
at least two points on each occupied open ray. -/
def TwelveForms (C : IndexedSpokes) (q : ℝ) : Prop :=
  (q = 2 ∧ (C.TripleForm 2 2 1 1 ∨ C.QuadForm 1 2)) ∨
  (q^2 = 2*q+1 ∧ (C.TripleForm 2 2 1 (q-1) ∨ C.QuadForm (q-1) (q-1))) ∨
  (q^2 = q+1 ∧ (C.GoldenTriples q ∨ C.PentaForm q))

namespace SmallRate

variable {C : IndexedSpokes} {q : ℝ} (L : C.SmallRate q)
include L

theorem triple_rel (hs : C.s = 3) (i : ℤ) :
    L.r i * L.t (i+1) = 1 ∧ L.r (i+1) = L.t i * L.t (i+1) := by
  have h : (-(L.r i * L.t (i+1))) • C.p i +
      (L.t i * L.t (i+1) - L.r (i+1)) • C.p (i+1) =
      (-1:ℝ) • C.p i + (0:ℝ) • C.p (i+1) := by
    calc
      _ = C.p (i+1+2) := by
        rw [L.recurrence,show i+1+1=i+2 by omega,L.recurrence i]
        module
      _ = _ := by rw [show i+1+2=i+C.s by omega,C.turn,neg_smul,one_smul,zero_smul,add_zero]
  obtain ⟨h₁,h₂⟩ := smul_add_inj (C.adj_pos i).ne' h
  constructor <;> linarith

theorem triple_t (hs : C.s = 3) (i : ℤ) : L.t i = L.r i * L.r (i+1) := by
  obtain ⟨h₁,h₂⟩ := L.triple_rel hs i
  rw [h₂,mul_left_comm,h₁,mul_one]

theorem triple_cycle (hs : C.s = 3) (i : ℤ) :
    L.r i * L.r (i+1) * L.r (i+2) = 1 := by
  rw [show i+2=i+1+1 by omega,mul_assoc,← L.triple_t hs]
  exact (L.triple_rel hs i).1

theorem triple_anchor (hs : C.s = 3) (i : ℤ) (hr : L.r (i+2)=1) : L.t i = 1 := by
  have h := L.triple_cycle hs i
  rwa [hr,mul_one,← L.triple_t hs] at h

theorem triple_intro (hs : C.s = 3) (i : ℤ) {m n : ℕ} {r t : ℝ}
    (hi : C.d i = m) (hj : C.d (i+1) = n) (hk : C.d (i+2) = n)
    (hr : L.r i = r) (ht : L.t i = t) : C.TripleForm m n r t := by
  exact ⟨hs,i,hi,hj,hk,by rw [L.recurrence i,hr,ht]⟩

theorem at_most_five : C.s ≤ 5 := by
  by_contra! h
  have R : C.Rate q := ⟨h,L.symm,L.many,L.powers⟩
  obtain ⟨U⟩ := C.plain_of_rate (by omega) L.symm L.many L.powers
    R.golden_impossible R.silver_impossible
  exact U.impossible

end SmallRate

end IndexedSpokes

end Directions.Critical
