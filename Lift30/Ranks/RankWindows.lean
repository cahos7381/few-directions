/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankVisits

/-!
# A stationary mark seen anywhere is eventually seen in every
# fixed positive-proportion rank window on both sides
-/

@[expose] public section
open Filter MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

def Fills (P : ℤ → Prop) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ n : ℕ in atTop,
    ∃ i : ℤ, a*n < (i:ℝ) ∧ (i:ℝ) < b*n ∧ P i

theorem Fills.mono {P R : ℤ → Prop} (h : Fills P) (hi : ∀ i, P i → R i) : Fills R := by
  intro a b ha hb
  filter_upwards [h a b ha hb] with n hn
  obtain ⟨i,hl,hr,hh⟩ := hn
  exact ⟨i,hl,hr,hi i hh⟩

theorem fills_of_short {P : ℤ → Prop} (hu : ∃ᶠ i : ℤ in atTop, P i)
    (hs : ∀ m : ℕ, 0 < m → ∀ᶠ k : ℕ in atTop, P k →
      ∃ l : ℕ, k < l ∧ m*(l-k) ≤ k ∧ P l) : Fills P := by
  intro a b ha hb
  obtain ⟨m,hm⟩ := exists_nat_gt (a/(b-a))
  have ht : 0 < (m:ℝ) := (div_pos ha (sub_pos.mpr hb)).trans hm
  have hm' := (div_lt_iff₀ (sub_pos.mpr hb)).mp hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs m (by exact_mod_cast ht))
  obtain ⟨p,hp,hp'⟩ := frequently_atTop.mp hu N
  have hr : Tendsto (fun n : ℕ => a*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  filter_upwards [hr.eventually (eventually_ge_atTop (p:ℝ)),eventually_gt_atTop 0] with n hn hn'
  obtain ⟨B,hB⟩ := exists_int_gt (a*n)
  obtain ⟨k,⟨hk,hk'⟩,hmax⟩ := Int.exists_greatest_of_bdd
    (P:=fun i => (i:ℝ) ≤ a*n ∧ P i)
    ⟨B,fun _ h => by exact_mod_cast (h.1.trans hB.le)⟩ ⟨p,hn,hp'⟩
  have hpk := hmax p ⟨hn,hp'⟩
  have hk₀ : (k.toNat:ℤ) = k := by omega
  obtain ⟨l,hl,hl',hh⟩ := hN k.toNat (by omega) (by rwa [hk₀])
  refine ⟨l,?_,?_,hh⟩
  · by_contra! he
    have := hmax _ ⟨he,hh⟩
    omega
  have hx : (m:ℝ)*((l:ℝ)-(k:ℝ)) ≤ k := by
    have h : (m:ℤ)*((l:ℤ)-k) ≤ k := by
      rw [← hk₀,← Nat.cast_sub hl.le]
      exact_mod_cast hl'
    exact_mod_cast h
  have hy := mul_lt_mul_of_pos_right hm' (show 0 < (n:ℝ) by exact_mod_cast hn')
  apply lt_of_mul_lt_mul_left _ ht.le
  push_cast
  linarith only [hx,hk,hy,mul_le_mul_of_nonneg_left hk ht.le]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : ℤ → Set Ω}

theorem Stationary.fills (h : Stationary μ E) :
    ∀ᵐ ω ∂μ, (∃ i, ω ∈ E i) → Fills (fun i => ω ∈ E i) := by
  filter_upwards [h.unbounded,h.short] with ω hu hs he
  exact fills_of_short (hu he) hs

theorem Stationary.both (h : Stationary μ E) :
    ∀ᵐ ω ∂μ, (∃ i, ω ∈ E i) →
      Fills (fun i => ω ∈ E i) ∧ Fills (fun i => ω ∈ E (-i)) := by
  filter_upwards [h.fills,h.reflect.fills] with ω h₁ h₂ he
  refine ⟨h₁ he,h₂ ?_⟩
  obtain ⟨i,hi⟩ := he
  exact ⟨-i,by simpa only [neg_neg] using hi⟩

end Directions.BandGap.Lift.Rank
