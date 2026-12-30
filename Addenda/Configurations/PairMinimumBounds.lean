module

public import Addenda.Results.JamisonSpanClass

/-!
# Which direction counts have a saturated two-defect model
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Minimum

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise
open Turn.DoubleArc
open Turn.Span

theorem full (hn : 5≤n) :
    Realized n m 2 m ↔ n≤m ∧ (m+7<3*n ∨ m+7=3*n ∧ Even n) := by
  rw [spectrum_first hn,Span.spectrum]
  split_ifs with h h'
  · simp only [le_refl,true_or,and_true,true_and,imp_self,h]
    omega
  · have ht : Odd m := h'.elim id id
    have hv : m+7≠3*n := by
      rw [Nat.odd_iff] at ht
      have := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h)
      omega
    simp only [le_refl,true_or,and_true,true_and,h,and_false,or_false]
    omega
  unfold Span.allowed
  simp [h]
  omega

theorem every (hn : 5≤n) (hm : n≤m) (hl : m+7≤3*n) :
    Realized n m 2 m ∨ (Odd n ∧ m+7=3*n ∧ Realized n m 2 (m+1)) := by
  rw [full hn]
  rcases hl.eq_or_lt with hu|hu
  · rcases Nat.even_or_odd n with he|he
    · exact .inl ⟨hm,.inr ⟨hu,he⟩⟩
    exact .inr ⟨he,hu,top_build hn he hu (by omega)⟩
  exact .inl ⟨hm,.inl hu⟩

theorem least (hn : 5≤n) (hm : n≤m) (hl : m+7≤3*n) :
    IsLeast {N | Realized n m 2 N}
      (if Odd n ∧ m+7=3*n then m+1 else m) := by
  split_ifs with h
  · exact ⟨top_build hn h.1 h.2 (by omega),fun N hN => (top_iff hn h.1 h.2).mp hN⟩
  refine ⟨(every hn hm hl).resolve_right (fun h' => h ⟨h'.1,h'.2.1⟩),?_⟩
  rintro N ⟨P,hp,-,hx,rfl,hv,ho⟩
  exact ho.fits.count ho.1

end Turn.Minimum

end Directions
