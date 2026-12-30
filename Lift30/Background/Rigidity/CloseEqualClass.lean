module

public import Lift30.Background.Rigidity.CloseEqualChoice

/-!
# Affine characterization of the gap below twice the missing ratio order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin

open Turn.Neck Turn.Run


def crown (r d : ℕ) (δ : ℂ) := make r d δ (front r d)

theorem Pair.big (f : Pair S r d δ) (hr : 1<r) : 5≤S.card := by
  have := f.slack hr
  have := f.depth
  omega

theorem Pair.short (f : Pair S r d δ) (hr : 1<r) (hj : j<2*d)
    (ha : Attained S j) : Consecutive S r d := by
  have hs : j<S.card := by
    have := Nat.mul_le_mul_right d (show 2≤r by omega)
    rw [f.size_exact];omega
  obtain ⟨g,hg,hb⟩ := f.steps (ha.extract f.border.unit hs)
  exact f.consecutive hr hg (hb.trans_lt hj)

theorem Pair.class_of_consecutive (f : Pair S r d δ) (hr : 1<r)
    (h : Consecutive S r d) : affineClass S=affineClass (crown r d δ) := by
  obtain ⟨f',hc⟩ := front_make hr f.depth f.odd f.step
  apply (pair_equiv f f' (f.big hr)).mpr
  rw [hc]
  rcases h with h|h
  · exact .inl h
  exact .inr (.inr (.inl (by rw [h,inv_inv])))

theorem Pair.minimum (f : Pair S r d δ) (hr : 1<r)
    (h : affineClass S=affineClass (crown r d δ)) : Attained S (d+1) := by
  obtain ⟨f',hc⟩ := front_make hr f.depth f.odd f.step
  exact (f'.attains hr hc).move h.symm

theorem Pair.small_iff (f : Pair S r d δ) (hr : 1<r) :
    (∃ j<2*d, Attained S j) ↔ Consecutive S r d := by
  refine ⟨fun ⟨_,hj,ha⟩ => f.short hr hj ha,fun h => ?_⟩
  exact ⟨d+1,by have := f.depth;omega,f.minimum hr (f.class_of_consecutive hr h)⟩

theorem Pair.min_iff (f : Pair S r d δ) (hr : 1<r) :
    Attained S (d+1) ↔ affineClass S=affineClass (crown r d δ) :=
  ⟨fun h => f.class_of_consecutive hr (f.short hr (by have := f.depth;omega) h),f.minimum hr⟩

theorem Pair.reverse_class (f : Pair S r d δ) (hr : 1<r) :
    affineClass S=affineClass S⁻¹ :=
  (affine_iff f.border.unit (inverse_pair f).border.unit (f.big hr)).mpr
    ⟨1,one_ne_zero,.inr (shift_one _)⟩

end Turn.Rim

end Directions
