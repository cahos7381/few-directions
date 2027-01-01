/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemRowSpokes

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A horizontal representative for the three-row arrays, including the empty chains. -/

namespace System

namespace Rows

theorem system {r : ℕ} (hr : 2 ≤ r) (m n : ℕ) : HasCompleteSystem (rowModel r m n) := by
  rcases (halves m n).eq_empty_or_nonempty with h|h
  · have hu : spoke 0 ∈ rowModel r m n := by simpa using upper_mem m n (show 0<r by omega)
    have hv : spoke ((r:ℝ)-1) ∈ rowModel r m n := by
      rw [←show ((r-1:ℕ):ℝ)=(r:ℝ)-1 by rw [Nat.cast_sub (by omega),Nat.cast_one]]
      exact upper_mem m n (show r-1<r by omega)
    have hn : spoke ((r:ℝ)-1) ≠ spoke 0 := by
      intro he
      have h₁ := congrArg Complex.re he
      have h₂ : (2:ℝ) ≤ r := by exact_mod_cast hr
      simp [spoke] at h₁
      linarith
    obtain ⟨z,hz,he⟩ := shorten hv hu hn
    rw [horizontal hn rfl] at he
    exact of_angles hz he (represent hr m n)
      (fun _ hf => upper_contact (horizontal_line hz he) h hf) (compatible _ _)
  obtain ⟨a,ha⟩ := h
  have hn : (0:ℂ) ≠ X a := fun he => (Pos.halves m n a ha).ne (congrArg Complex.re he)
  have ha' : X a ∈ rowModel r m n := X_mem _ (Or.inr (Or.inl ha))
  obtain ⟨z,hz,he⟩ := shorten (origin_model ..) ha' hn
  rw [horizontal hn rfl] at he
  exact of_angles hz he (represent hr m n)
    (fun _ hf => middle_contact (horizontal_line hz he) hf) (compatible _ _)

end Rows

end System

variable {P : Finset ℂ}

theorem Tricolumnar.system (h : Tricolumnar P) : HasCompleteSystem P := by
  obtain ⟨F,r,m,n,hr,he⟩ := h
  rw [←hasCompleteSystem_image_iff F,he]
  exact System.Rows.system hr m n

end Directions.Critical
