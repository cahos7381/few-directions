/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Windows.CertBridge0
public import Critical31.Windows.CertBridge1
public import Critical31.Windows.CertBridge2
public import Critical31.Windows.CertBridge3
public import Critical31.Windows.CertBridge4
public import Critical31.Windows.CertBridge5
public import Critical31.Rational.CriticalRational
public import Critical31.Geometry.CriticalConstant
public import Critical31.Rational.CriticalSingleReduction
public import Critical31.Rational.CriticalAsymSingle
public import Critical31.Fan.CriticalFanFour
public import Critical31.Geometry.CriticalFamilies

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Cert.Single

namespace IndexedSpokes

variable {C : IndexedSpokes}

/-- Polynomial windows checked by the kernel, including the exceptional
values handled separately in the rational branches. -/
theorem SingleContext.symbolic (H : C.SingleContext) : C.SymbolicWindows :=
  ⟨symbolic0 H.windows,symbolic1 H.windows,symbolic2 H.windows,
   symbolic3 H.windows,symbolic4 H.windows,symbolic5 H.windows⟩

theorem SingleContext.constant (H : C.SingleContext) :
    ∃ a : ℝ, 0 < a ∧ ∀ i : ℤ, C.p (i+2) = a • C.p (i+1) - C.p i :=
  C.constant_of_windows H H.symbolic H.rational

end IndexedSpokes

namespace ScaledFan

variable {P : Finset ℂ} (C : ScaledFan P)

/-- Singleton spokes without any general-position assumption. -/
theorem singleton_models (h : Critical P) (hs : 9 ≤ C.s)
    (hd : ∀ i : ℤ, C.indexed.d i = 1) :
    Tricolumnar P ∨ PolygonWithCenter P := by
  have ht : C.T = 1 := C.indexed.symmetric_of_single
    (show 6 ≤ C.s by omega) hd
  by_cases hr : Tricolumnar P
  · exact Or.inl hr
  have H : C.indexed.SingleContext :=
    ⟨hs,ht,hd,fun i hh => hr (C.four_points h ht (by omega) i
      (hd _) (hd _) (hd _) (hd _) hh.1 hh.2)⟩
  exact Or.inr (C.constant_polygon h ht hd H.constant)

theorem single_weight (hd : ∀ i : ℤ, C.indexed.d i = 1) :
    C.indexed.weight = C.s := by
  change ∑ i ∈ range C.s, C.indexed.d i = C.s
  simp [hd]

end ScaledFan

end Directions.Critical
