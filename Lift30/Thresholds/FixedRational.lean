/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedCap
/-!
# The rational and integral direction spectra in general position
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

def LatticeCount (n m : ℕ) : Prop :=
  ∃ P : Finset ℂ, P.card=n ∧ NoThreeCollinear P ∧ IntegerPoints P ∧ (slopes P).card=m

/-- Three alternatives in the upper direction range. -/
def RationalSpectrum (n m : ℕ) : Prop :=
  (2*n≤m+3 ∧ m≤n.choose 2) ∨
  (m+4=2*n ∧ (2∣n ∨ 6∣(n+1))) ∨ (m+6=2*n ∧ 6∣n)

theorem LatticeCount.field (K : IntermediateField ℚ ℝ) (h : LatticeCount n m) :
    FieldCount K n m := by
  obtain ⟨P,hc,hg,hp,hm⟩ := h
  refine ⟨P,hc,hg,?_,hm⟩
  intro z hz
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hp z hz
  unfold PointOver
  rw [ha,hb]
  exact ⟨IntermediateField.intCast_mem ..,IntermediateField.intCast_mem ..⟩

theorem RationalSpectrum.sample (h : RationalSpectrum n m) (hn : 9≤n) :
    ∃ P, SampleSet P n ∧ (lines P).card = m := by
  rcases h with ⟨hl,hu⟩|⟨hm,he|ho⟩|⟨hm,hd⟩
  · exact integer_high (by omega) hl hu
  · exact integer_even (by omega) (even_iff_two_dvd.mpr he) hm
  · rw [show m=Arithmetic.minimum n by unfold Arithmetic.minimum Arithmetic.saving;split_ifs <;> omega]
    exact attain (by omega)
  rw [show m=Arithmetic.minimum n by unfold Arithmetic.minimum Arithmetic.saving;split_ifs;omega]
  exact attain (by omega)

theorem sample_lattice (h : ∃ P, SampleSet P n ∧ (lines P).card = m) : LatticeCount n m := by
  obtain ⟨P,⟨hi,hg,_,_,hc⟩,hm⟩ := h
  exact ⟨P,hc,no_three_iff.mpr hg,hi,(card_slopes P).trans hm⟩

theorem Eligible.one (ha : Eligible 1 t) : t=4 ∨ t=6 := by
  have := ha.le_cap
  rw [cap_one] at this
  have hl := ha.1
  have hq := ha.2
  by_cases he : t=5
  · subst t
    exact absurd hq (by decide)
  omega

theorem regular_rational (ht : Eligible 1 t) (hr : RegularSaving n s t)
    (hm : m+s=2*n) (hs : 4≤s) : RationalSpectrum n m := by
  refine .inr ?_
  rcases ht.one with rfl|rfl <;>
    rcases hr with ⟨_,_⟩|⟨_,_,_⟩|⟨_,h⟩|⟨_,he,h⟩
  all_goals try omega
  all_goals unfold Offset at h
  all_goals try omega
  obtain ⟨_,e,h₁,ho,hd⟩ := he
  have h₂ := Nat.le_of_dvd (by decide) hd
  obtain ⟨u,hu⟩ := ho
  have : e=3 := by omega
  rw [this] at hd
  exact absurd hd (by decide)

theorem Five.rational_counts (h : Five) :
    ∃ N : ℕ, ∀ n m : ℕ, N≤n →
      (FrameCount ⊥ n m ↔ RationalSpectrum n m) ∧
      (FieldCount ⊥ n m ↔ RationalSpectrum n m) ∧
      (LatticeCount n m ↔ RationalSpectrum n m) ∧
      (RationalSpectrum n m → ∃ P, SampleSet P n ∧ (lines P).card=m) := by
  obtain ⟨N,hN⟩ := h.all
  refine ⟨max N 9,?_⟩
  intro n m hn
  have hf : FrameCount ⊥ n m → RationalSpectrum n m := by
    intro hm
    obtain ⟨t,ht,ha⟩ := (hN n m (by omega) ⊥).1.mp hm
    by_cases hs : 2*n≤m+3
    · obtain ⟨P,rfl,_,_,rfl⟩ := hm
      exact .inl ⟨hs,by rw [card_slopes];exact lines_le_choose _⟩
    have he := admissible_eligible (d:=1) (by rw [IntermediateField.finrank_bot]) ha
    have hb := he.le_cap
    rw [cap_one] at hb
    have hl : 3≤2*n-m := by omega
    exact regular_rational he ((regular_iff (by omega) ha.1 (by omega) hl
      (by omega : m+(2*n-m)=2*n)).mp ht) (by omega) (by omega)
  have ht : RationalSpectrum n m → LatticeCount n m :=
    fun hh => sample_lattice (hh.sample (by omega))
  exact ⟨⟨hf,fun hh => ((ht hh).field ⊥).frame⟩,⟨fun hh => hf hh.frame,fun hh => (ht hh).field ⊥⟩,
    ⟨fun hh => hf (hh.field ⊥).frame,ht⟩,fun hh => hh.sample (by omega)⟩

theorem Five.rational_minimum (h : Five) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n →
      IsLeast {m | FrameCount ⊥ n m} (Arithmetic.minimum n) ∧
      IsLeast {m | FieldCount ⊥ n m} (Arithmetic.minimum n) ∧
      IsLeast {m | LatticeCount n m} (Arithmetic.minimum n) := by
  obtain ⟨N,hN⟩ := h.rational_counts
  refine ⟨max N 3,?_⟩
  intro n hn
  have hh := sample_lattice (attain (by omega : 3≤n))
  have hl : IsLeast {m | FrameCount ⊥ n m} (Arithmetic.minimum n) := by
    refine ⟨(hh.field ⊥).frame,?_⟩
    intro m hm
    have := (hN n m (by omega)).1.mp hm
    unfold RationalSpectrum at this
    unfold Arithmetic.minimum Arithmetic.saving
    split_ifs <;> omega
  exact ⟨hl,⟨hh.field ⊥,fun _ hm => hl.2 (FieldCount.frame hm)⟩,
    hh,fun _ hm => hl.2 ((LatticeCount.field ⊥ hm).frame)⟩

end Directions.BandGap.Lift.Drop
