/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfGolden

/-!
# Non-torsion of a rotation obtained from a seventh concurrent chord
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Resonance
open _root_.Directions.Chord

open scoped ComplexConjugate

variable {k h : ℕ} {w v : ℂ}

theorem real (hw : IsPrimitiveRoot w 60) : conj (pole (w^3))=pole (w^3) := by
  rw [value hw]
  exact Wheel.Thirty.conjugate (hw.pow (by decide) (by decide)) (show 9+6=15 by decide)

theorem pure (hw : IsPrimitiveRoot w 60) (hk : 0<k) :
    Wheel.ends (60*k) (pole (w^3)) ⊆ roots 30 := by
  have he : (Wheel.ends 30 (pole (w^3))).card=14 := by
    rw [value hw]
    exact Wheel.Seven.exact_ends Wheel.ceiling (hw.pow (by decide) (by decide)) (k:=1) (by decide)
  have hs : roots 30 ⊆ roots (60*k) := by
    intro x hx
    rw [mem_roots (by omega : 0<60*k),show 60*k=30*(2*k) by omega,pow_mul,
      (mem_roots (by decide : 0<30)).mp hx,one_pow]
  have ht : Wheel.ends 30 (pole (w^3)) ⊆ Wheel.ends (60*k) (pole (w^3)) :=
    fun _ hx => mem_filter.mpr ⟨hs (mem_filter.mp hx).1,hs (mem_filter.mp hx).2⟩
  rw [←eq_of_subset_of_card_le ht (by rw [he,cardinal hw hk])]
  exact filter_subset ..

theorem power_mem (hv : IsPrimitiveRoot v 20) (hk : 0<k) (j : ℕ) :
    v^j ∈ roots (60*k) := by
  rw [mem_roots (by omega : 0<60*k),←pow_mul,mul_comm j,show 60*k=20*(3*k) by omega,
    pow_mul,pow_mul,hv.pow_eq_one,one_pow,one_pow]

theorem power_out (hv : IsPrimitiveRoot v 20) {j : ℕ} (hj : Odd j) : v^j∉roots 30 := by
  intro hx
  have he := (mem_roots (by decide : 0<30)).mp hx
  rw [←pow_mul] at he
  have := hv.dvd_of_pow_eq_one _ he
  rw [Nat.odd_iff] at hj
  omega

theorem non_torsion (hw : IsPrimitiveRoot w 60) (hh : 0<h) : shift (w^3)^h ≠ 1 := by
  intro he
  have hv : IsPrimitiveRoot (w^3) 20 := hw.pow (by decide) (by decide)
  have ht : shift (w^3) ∈ roots (60*h) := by
    rw [mem_roots (by omega : 0<60*h),mul_comm 60,pow_mul,he,one_pow]
  have hs := power_mem hv hh 1
  rw [pow_one] at hs
  have ha := pure hw hh (mem_filter.mpr ⟨hs,ht⟩)
  exact power_out hv (show Odd 1 by decide) (by rwa [pow_one])

theorem unit (hw : IsPrimitiveRoot w 60) : ‖shift (w^3)‖=1 := by
  have hu := (show IsPrimitiveRoot (w^3) 20 from hw.pow (by decide) (by decide)).norm'_eq_one
      (by decide)
  have ho := (valid hw (show 0<1 by decide)).off
  have hn : w^3-pole (w^3)≠0 := sub_ne_zero.mpr (fun e => ho (e ▸ hu))
  rw [shift,partner,fan,code,norm_div,norm_neg,norm_div,norm_conj,div_self (norm_ne_zero_iff.mpr hn),
    hu,div_one]

theorem full (hw : IsPrimitiveRoot w 60) (hk : 0<k) : Full (60*k) (shift (w^3)) := by
  refine ⟨by omega,even_iff_two_dvd.mpr (by omega),unit hw,?_⟩
  rw [←pow_mul]
  exact non_torsion hw (by omega)

end Resonance
end HalfFan

end Directions.BandGap.Lift

