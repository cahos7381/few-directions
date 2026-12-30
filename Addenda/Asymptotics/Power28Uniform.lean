module

public import Addenda.Asymptotics.Power28Class

/-!
# Removing the weak-limit dependence of the polynomial scale
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open MeasureTheory Filter
open scoped Topology

variable {P : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {R B c q ρ : ℝ} {a : ℕ}

theorem tight_of_limits {Q : ℕ → Finset ℂ → Prop} (hc : c < 2)
    (hm : ∀ m n P, m ≤ n → Q m P → Q n P)
    (hq : ∀ S μ Λ B, Limit S μ Λ B c → (∀ i, Sample (S i) c) →
      ∃ m : ℕ, ∀ᶠ i in atTop, Q m (S i)) :
    ∃ m : ℕ, Ultimately c (Q m) := by
  unfold Ultimately
  by_contra! hh
  choose S hp hn hfail using fun i : ℕ => hh i i
  obtain ⟨φ,μ,Λ,B,hφ,h⟩ := class_limit hc hp hn
  obtain ⟨m,ht⟩ := hq _ _ _ _ h (fun i => hp (φ i))
  obtain ⟨i,hi,hle⟩ := (ht.and (hφ.tendsto_atTop.eventually (eventually_ge_atTop m))).exists
  exact hfail (φ i) (hm _ _ _ hle hi)

def Scales (c ρ : ℝ) (a : ℕ) : Prop :=
  ∀ P μ Λ R, Limit P μ Λ R c → (∀ i, Sample (P i) c) →
    ∃ J : ℕ, (∀ k : ℕ, 0 < k → ∀ᶠ i in atTop,
      k*(P i \ kept (P i) ρ 1 J).card ≤ (P i).card) ∧
      (∀ k : ℕ, 0 < k → ∀ᶠ i in atTop,
      k*(closeSet (P i) (radius ρ (fullDepth a 1) (P i).card)).card ≤ (P i).card)

theorem uniform_scale (hc : c < 2) :
    ∃ B q a ρ, Uniform c B q a ∧ 0 < ρ ∧ ρ < 1 ∧ ρ ≤ q ∧ Scales c ρ a := by
  obtain ⟨B,q,a,hu⟩ := uniform hc
  obtain ⟨C,hC,hbase⟩ := pick_base hu.pos B a
  let ρ := Real.exp (-(C:ℝ))
  have hρ : ρ < 1 := hbase.unit.trans_lt (by norm_num)
  have ha : 0 < a := lt_of_lt_of_le (by decide : 0 < 2) hu.two
  refine ⟨B,q,a,ρ,hu,hbase.pos,hρ,hbase.small,?_⟩
  intro S μ Λ R h he
  have hf := hu.along h he
  obtain ⟨J,htrim⟩ := trim_at h hc (show 0 < 1 by decide) hu.positive hu.pos hu.tiny hC hbase hf
  exact ⟨J,htrim,limit_at h hbase.pos hρ hu.positive ha hu.tiny (show 0 < 1 by decide)
    (by simpa using hbase.small) hf htrim⟩

/-- A polynomial separation exponent depending only on the permitted direction ratio,
uniform in all isotropic regular configurations without a principal conic. -/
theorem uniform_close (hc : c < 2) :
    ∃ A : ℕ, 0 < A ∧ ∀ k : ℕ, 0 < k → Ultimately c (fun P =>
      k*(closeSet P (((P.card:ℝ)^A)⁻¹)).card ≤ P.card) := by
  obtain ⟨_,_,a,ρ,_,hp,_,_,hsc⟩ := uniform_scale hc
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
  obtain ⟨K,hK,hk⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually_lt_const (pow_pos hp (fullDepth a 1)))).exists
  refine ⟨K,hK,?_⟩
  intro k hk'
  apply of_limits hc
  intro S μ Λ R h he
  obtain ⟨_,_,hA⟩ := hsc _ _ _ _ h he
  filter_upwards [hA k hk'] with i hi
  exact (Nat.mul_le_mul_left k (card_le_card
    (close_mono (inverse_le (card_pos.mpr (h.nonempty i)) hp hk.le)))).trans hi

end Directions.BandGap.Escape28.Power28

