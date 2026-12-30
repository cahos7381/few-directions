module

public import Lift30.Background.Structure.BorderOrderPhase

/-!
# Least polygon orders of a normalized step
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


theorem punctured_minimum (hn : 5≤P.card) (hq : 1≤q) (hw : ‖w‖=1)
    (ha : P.image F=punctured w q) (hN : 0<N) :
    ExactOrder P N ↔ IsPrimitiveRoot w N := by
  constructor
  · intro ho
    refine ⟨(punctured_order hn hq hw ha hN).mp ho.fits,?_⟩
    intro j hj
    by_cases h : j=0
    · rw [h];exact dvd_zero _
    have hp : 0<j := by omega
    exact (ho.2 _ hp).mp ((punctured_order hn hq hw ha hp).mpr hj)
  intro h
  exact ⟨hN,fun j hj => (punctured_order hn hq hw ha hj).trans (h.pow_eq_one_iff_dvd j)⟩

theorem staggered_minimum (hn : 5≤P.card) (hq : 2≤q) (hg : ‖g‖=1)
    (ha : P.image F=staggered g q) (hN : 0<N) :
    ExactOrder P N ↔ Even N ∧ IsPrimitiveRoot (g^2) (N/2) := by
  constructor
  · intro ho
    obtain ⟨k,hk,hg'⟩ := (staggered_order hn hq hg ha hN).mp ho.fits
    rw [show N/2=k by omega]
    refine ⟨⟨k,by omega⟩,hg',?_⟩
    intro j hj
    by_cases h : j=0
    · rw [h];exact dvd_zero _
    have hp : 0<2*j := by omega
    have hh := (ho.2 _ hp).mp ((staggered_order hn hq hg ha hp).mpr ⟨j,rfl,hj⟩)
    rw [hk] at hh
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hh
  rintro ⟨⟨k,hk⟩,h⟩
  rw [show N/2=k by omega] at h
  refine ⟨hN,fun j hj => ?_⟩
  rw [staggered_order hn hq hg ha hj,show N=2*k by omega]
  constructor
  · rintro ⟨r,rfl,hr⟩
    exact Nat.mul_dvd_mul_left 2 (h.dvd_of_pow_eq_one _ hr)
  rintro ⟨r,rfl⟩
  exact ⟨k*r,mul_assoc ..,(h.pow_eq_one_iff_dvd _).mpr (dvd_mul_right ..)⟩

theorem square_base (hN : 0<N) (he : Even N) :
    IsPrimitiveRoot ((base N^i)^2) (N/2) ↔ i.Coprime (N/2) := by
  obtain ⟨k,hk⟩ := he
  have hd : 2∣N := ⟨k,by omega⟩
  rw [swap_square]
  exact ((base_prim hN).pow_of_dvd (by decide : 2≠0) hd).pow_iff_coprime (by omega) _

theorem large_step (h : IsPrimitiveRoot w N) (hl : k≤N) : Distinct w k :=
  fun _ ha hb => h.pow_ne_one_of_pos_of_lt ha.ne' (hb.trans_le hl)

end Turn.Margin

end Directions
