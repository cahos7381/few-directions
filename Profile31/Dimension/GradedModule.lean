/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.GradedLetters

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

/-- Membership in the module over the integer polynomial ring, with some finite
degree and coefficient budget. -/
def Generated (q : Fin d → ℂ) (P : Finset ℂ) (x : ℂ) : Prop :=
  ∃ n, Word (letters q P n) x n

namespace Generated

theorem of_mem (hx : x ∈ P) : Generated q P x := ⟨1, .atom (seed _ _ hx)⟩

theorem add (hx : Generated q P x) (hy : Generated q P y) : Generated q P (x+y) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  exact ⟨n+m, (widen hn (letters_mono (by omega))).add (widen hm (letters_mono (by omega)))⟩

theorem mul (hx : Generated q {1} x) (hy : Generated q P y) : Generated q P (x*y) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  exact ⟨n+m+m*n, (widen (multiply hn hm) (letters_mono (by omega))).weaken (by omega)⟩

theorem of_scalar (hx : x ∈ Algebra.adjoin ℤ (Set.range q)) : Generated q {1} x := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨1, .atom (unit q i)⟩
  | algebraMap z =>
    obtain ⟨n, h⟩ := (Word.atom (mem_singleton_self (1:ℂ))).exists_smul z
    exact ⟨n, by simpa [zsmul_eq_mul] using widen h (fun _ h => seed q n h)⟩
  | add _ _ _ _ hx hy => exact add hx hy
  | mul _ _ _ _ hx hy => exact mul hx hy

theorem of_span_mul {B : Finset ℂ}
    (hx : x ∈ Submodule.span (Algebra.adjoin ℤ (Set.range q)) (↑B : Set ℂ))
    (h : ∀ b ∈ B, b*u ∈ P) : Generated q P (x*u) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact of_mem (h _ hy)
  | zero => rw [zero_mul]; exact ⟨0, .zero⟩
  | add x y _ _ hx hy => rw [add_mul]; exact hx.add hy
  | smul r x _ hx =>
    change Generated q P ((r.val*x)*u)
    rw [mul_assoc]
    exact (of_scalar r.property).mul hx

theorem uniform (h : ∀ y ∈ Q, Generated q P y) :
    ∃ c, 0 < c ∧ ∀ y ∈ Q, Word (letters q P c) y c := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert y Q _ ih =>
    obtain ⟨n, hn⟩ := h y (mem_insert_self _ _)
    obtain ⟨c, hc, hh⟩ := ih (fun z hz => h z (mem_insert_of_mem hz))
    refine ⟨n+c, by omega, ?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact (widen hn (letters_mono (by omega))).weaken (by omega)
    · exact (widen (hh _ hz) (letters_mono (by omega))).weaken (by omega)

end Generated

end Graded

end ComplexGap


end Directions.Critical
