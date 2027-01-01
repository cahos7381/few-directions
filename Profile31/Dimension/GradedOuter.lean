/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.GradedEnvelope

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Graded
open Algebraic
variable {P Q : Finset ℂ} {x y u : ℂ} {a b L : ℕ}

/-- Push the one-step budget through a growing alphabet. -/
theorem advance (h : Word (letters q P a) x n)
    (hu : ∀ p ∈ P, Word (letters q P b) (u*p) m) :
    Word (letters q P (a+b)) (u*x) (n*m) := by
  apply push h
  intro y hy
  obtain ⟨r, hr, p, hp, rfl⟩ := mem_letters.mp hy
  let w := ∏ i, q i ^ r i
  have hw : Word (letters q {1} a) w 1 :=
    .atom (mem_letters.mpr ⟨r, hr, 1, mem_singleton_self _, (mul_one w).symm⟩)
  rw [mul_left_comm]
  simpa only [mul_one] using multiply hw (hu p hp)

namespace Envelope

variable (E : Graded.Envelope q S)
variable {z : Chart} {l : ℕ}
/-- Every denominator-corrected translation has controlled word length. -/
def Rep (l : ℕ) (u : ℂ) : Prop :=
  u ≠ 0 ∧ ∀ z∈S, Word (letters q E.P (l*E.C)) (E.D^l*z.2/u) (E.C^l)

theorem initial : E.Rep 0 1 := by
  refine ⟨one_ne_zero,?_⟩
  intro z hz
  simp only [pow_zero,one_mul,div_one]
  exact Word.atom (Graded.seed _ _ (E.seed _ hz))

theorem pad (h : E.Rep l u) : E.Rep (l+1) u := by
  refine ⟨h.1,?_⟩
  intro z hz
  have hh := advance (h.2 z hz) E.up
  rw [←mul_div_assoc,←mul_assoc,←pow_succ',←pow_succ] at hh
  rw [Nat.succ_mul]
  exact hh

theorem pad_many (h : E.Rep l u) (n : ℕ) : E.Rep (l+n) u := by
  induction n with
  | zero => exact h
  | succ n ih => exact E.pad ih

theorem scaled (h : E.Rep l u) (hz : z∈S) (hn : z.1≠0) : E.Rep (l+1) (z.1*u) := by
  refine ⟨mul_ne_zero hn h.1,?_⟩
  intro w hw
  have hh := advance (h.2 w hw) (E.step z hz)
  rw [div_mul_div_comm,←mul_assoc,←pow_succ',←pow_succ] at hh
  rw [Nat.succ_mul]
  exact hh

theorem tube {Y : Finset ℂ} (hz : z∈S) (hn : z.1≠0) (h : ∀ u∈Y, E.Rep l u) (n : ℕ) :
    ∀ u∈Easy.tube (z.1*·) Y n, E.Rep (l+n) u := by
  induction n with
  | zero => simp [Easy.tube]
  | succ n ih =>
    intro u hu
    rw [Easy.tube] at hu
    rcases mem_union.mp hu with hu | hu
    · exact E.pad_many (h _ hu) (n+1)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact E.scaled (ih _ hv) hz hn

theorem outer_aux (hr : ∀ z∈S, z.1≠0) (hn : 0<n) {R : Finset Chart} (h : R ⊆ S) :
    ∃ U : Finset ℂ, 1 ∈ U ∧ U.card ≤ n^R.card ∧
      (∀ u∈U, E.Rep (n*R.card) u) ∧
      ∀ z∈R, ∃ Y : Finset ℂ, U = Easy.tube (z.1*·) Y n := by
  induction R using Finset.induction_on with
  | empty =>
    refine ⟨{1},by simp,by simp,?_,by simp⟩
    simpa using E.initial
  | @insert z R hz ih =>
    have hzs : z∈S := h (mem_insert_self _ _)
    obtain ⟨U,hu,hcard,hrep,hbox⟩ := ih (fun _ hx => h (mem_insert_of_mem hx))
    refine ⟨Easy.tube (z.1*·) U n,Easy.tube_contains _ _ hn hu,?_,?_,?_⟩
    · rw [card_insert_of_notMem hz,pow_succ']
      exact (Easy.tube_card _ _ _).trans (Nat.mul_le_mul_left _ hcard)
    · rw [card_insert_of_notMem hz,Nat.mul_succ]
      exact E.tube hzs (hr _ hzs) hrep n
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨_,rfl⟩
    obtain ⟨Y,rfl⟩ := hbox _ hw
    exact ⟨Easy.tube (z.1*·) Y n,Easy.tube_commute (fun x => mul_left_comm _ _ x) Y n n⟩

theorem outer (hr : ∀ z∈S, z.1≠0) (hn : 0<n) :
    ∃ U : Finset ℂ, 1 ∈ U ∧ U.card ≤ n^S.card ∧
      (∀ u∈U, E.Rep (n*S.card) u) ∧
      ∀ z∈S, n*(U.image (z.1*·) \ U).card ≤ U.card := by
  obtain ⟨U,hu,hcard,hrep,hbox⟩ := E.outer_aux hr hn (Subset.refl _)
  refine ⟨U,hu,hcard,hrep,?_⟩
  intro z hz
  obtain ⟨Y,rfl⟩ := hbox _ hz
  exact Easy.tube_boundary _ _ _

end Envelope

end Graded

end ComplexGap


end Directions.Critical
