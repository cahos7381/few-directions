module

public import Addenda.Limits.TraceOrderProbe

/-!
# Only divisibility-minimal tests contribute to the eventual period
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

def basic (n : ℕ) (B : Set ℕ) :=
  (tests n B).filter fun d => ∀ e∈tests n B, e∣d → e=d

def cycleSize (n : ℕ) (B : Set ℕ) := (basic n B).lcm id

def recurs (B : Set ℕ) (h : ℕ) := ∃ b : ℕ,∀ M≥b,M∈B ↔ M+h∈B

theorem test_bounds (hd : d∈tests n B) : 0<d ∧ d≤tinyCost n :=
  mem_Icc.mp (mem_filter.mp hd).1

theorem basic_test (hd : d∈basic n B) : d∈tests n B := (mem_filter.mp hd).1

theorem basic_dvd (hd : d∈tests n B) : ∃ e∈basic n B,e∣d := by
  let s := (tests n B).filter fun e => e∣d
  have hh : s.Nonempty := ⟨d,mem_filter.mpr ⟨hd,dvd_refl _⟩⟩
  obtain ⟨e,he,hm⟩ := s.exists_min_image id hh
  obtain ⟨hw,hl⟩ := mem_filter.mp he
  refine ⟨e,mem_filter.mpr ⟨hw,?_⟩,hl⟩
  intro k hk ht
  exact le_antisymm (Nat.le_of_dvd (test_bounds hw).1 ht)
    (hm _ (mem_filter.mpr ⟨hk,dvd_trans ht hl⟩))

theorem basic_union (hp : patterned n B) (hn : 0<n) (hm : primitiveBound n≤M) :
    M∈B ↔ ∃ d∈basic n B,d∣M := by
  rw [test_union hp hn hm]
  constructor
  · rintro ⟨d,hd,hu⟩
    obtain ⟨e,he,ht⟩ := basic_dvd hd
    exact ⟨e,he,dvd_trans ht hu⟩
  rintro ⟨d,hd,hu⟩
  exact ⟨d,basic_test hd,hu⟩

theorem cycle_pos (n : ℕ) (B : Set ℕ) : 0<cycleSize n B :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun _ hd => (test_bounds (basic_test hd)).1.ne')

theorem cycle_dvd (n : ℕ) (B : Set ℕ) :
    cycleSize n B ∣ (Icc 1 (tinyCost n)).lcm id :=
  Finset.lcm_dvd fun _ hd => dvd_lcm (mem_filter.mp (basic_test hd)).1

theorem cycle_repeats (hp : patterned n B) (hn : 0<n) (hh : cycleSize n B∣h)
    (hm : primitiveBound n≤M) : M∈B ↔ M+h∈B := by
  rw [basic_union hp hn hm,basic_union hp hn (hm.trans (Nat.le_add_right _ _))]
  refine exists_congr fun d => and_congr_right fun hd => ?_
  exact Nat.dvd_add_iff_left (dvd_trans (Finset.dvd_lcm (f:=id) hd) hh)

end Turn.Frequency

end Directions
