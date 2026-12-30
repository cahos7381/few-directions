module

public import Addenda.Limits.TraceOrderClass

/-!
# A single-order test for each possible eventual divisibility condition
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Frequency

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
  {n m i j k l h N J M : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {R : Finset ℂ → Prop} {ι : Type} {a : ι} {f : ι → ℝ}
variable {B : Set ℕ} {d e b r : ℕ}

def probe (n : ℕ) := 1+primitiveBound n*(tinyCost n).factorial

def tests (n : ℕ) (B : Set ℕ) :=
  (Icc 1 (tinyCost n)).filter fun d => d*probe n∈B

theorem tiny_lt (hn : 0<n) : tinyCost n<primitiveBound n := by
  have ht : tinyCost n ≤ ceilingSize n := Nat.le_mul_of_pos_left _ hn
  have hu : tinyCost n ≤ onset n := ht.trans (Nat.le_add_right ..)
  apply lt_of_lt_of_le _ (le_max_left (2*onset n) _)
  have := onset_pos hn
  omega

theorem probe_large (hd : 0<d) : primitiveBound n≤d*probe n := by
  apply le_trans _ (Nat.le_mul_of_pos_left _ hd)
  exact (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans (Nat.le_add_left ..)

theorem probe_dvd (he : 0<e) (hb : e≤tinyCost n) : e∣d*probe n ↔ e∣d := by
  rw [probe,mul_add,mul_one]
  exact (Nat.dvd_add_iff_left
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.dvd_factorial he hb) _) _)).symm

theorem test_fills (hp : patterned n B) (hn : 0<n) (hd : 0<d) :
    d*probe n∈B ↔ fills n B d := by
  constructor
  · intro h
    obtain ⟨e,he,hb,hw,hf⟩ := hp _ h ((tiny_lt hn).trans_le (probe_large hd))
    exact fun M hm ht => hf _ hm (dvd_trans ((probe_dvd he hb).mp hw) ht)
  intro hf
  exact hf _ (probe_large hd) (dvd_mul_right ..)

theorem mem_tests (hp : patterned n B) (hn : 0<n) :
    d∈tests n B ↔ 0<d ∧ d≤tinyCost n ∧ fills n B d := by
  simp only [tests,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.1.1,h.1.2,(test_fills hp hn h.1.1).mp h.2⟩,fun h =>
    ⟨⟨h.1,h.2.1⟩,(test_fills hp hn h.1).mpr h.2.2⟩⟩

theorem test_union (hp : patterned n B) (hn : 0<n) (hm : primitiveBound n≤M) :
    M∈B ↔ ∃ d∈tests n B,d∣M := by
  constructor
  · intro h
    obtain ⟨d,hd,hl,hv,hf⟩ := hp M h ((tiny_lt hn).trans_le hm)
    exact ⟨d,(mem_tests hp hn).mpr ⟨hd,hl,hf⟩,hv⟩
  rintro ⟨d,hd,hv⟩
  exact ((mem_tests hp hn).mp hd).2.2 _ hm hv

end Turn.Frequency

end Directions
