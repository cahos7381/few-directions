/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.SecondLower.CGSharpJoint
public import Profile31.SecondUpper.CGTaperEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Sharp

/-! Sharp second-order asymptotics. The lower inequality is uniform in
transcendental multipliers, and the upper inequality is uniform in all
nonzero multipliers. The two anchor points may be prescribed. -/

open Real

abbrev Price := Finset ℂ → ℂ → ℕ

def pairPrice (A : Finset ℂ) (q : ℂ) :=
  (A.filter (fun x => q*x∉A ∨ q*x+1∉A)).card

def jointPrice (A : Finset ℂ) (q : ℂ) := (Tail.joint A q).card

def trianglePrice (A : Finset ℂ) (q : ℂ) := excess A (ComplexGap.triangle q)

def SecondOrder (f : Price) :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ k : ℕ in atTop, ∀ q : ℂ,
    (Transcendental ℚ q → ∀ A : Finset ℂ, A.card=k →
      (k:ℝ)*(log (log k)-ε) ≤ (f A q:ℝ)*log k) ∧
    (q≠0 → ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
      (f A q:ℝ)*log k ≤ (k:ℝ)*(log (log k)+ε))

variable {f : Price}

theorem criterion
    (hl : ∀ {A : Finset ℂ} {q : ℂ}, Transcendental ℚ q → 2≤A.card → 64≤log (log A.card) →
      (A.card:ℝ)*(log (log A.card)-loss (log (log A.card))) ≤ (f A q:ℝ)*log A.card)
    (hu : ∀ ε : ℝ, 0<ε → ∀ᶠ k : ℕ in atTop, ∀ q : ℂ, q≠0 →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧ (f A q:ℝ)*log k ≤
        (k:ℝ)*(log (log k)+ε)) : SecondOrder f := by
  intro ε he
  filter_upwards [eventually_ge_atTop 2,Taper.large 64,loss_small he,hu ε he]
    with k hk h₁ h₂ h₃ q
  refine ⟨?_,h₃ q⟩
  rintro hs A rfl
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left h₂ _) (Nat.cast_nonneg _)).trans
    (hl hs hk h₁)

theorem pair_second : SecondOrder pairPrice := by
  refine criterion pair ?_
  intro ε he
  filter_upwards [pair_upper_second he] with k h q hq
  obtain ⟨A,h₀,h₁,ha,hh⟩ := h q hq
  have hv : pairPrice A q ≤ 1+pairPrice A q := by omega
  exact ⟨A,h₀,h₁,ha,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv)
    (log_natCast_nonneg _)).trans hh⟩

theorem joint_second : SecondOrder jointPrice := by
  refine criterion joint ?_
  intro ε he
  filter_upwards [joint_upper_second he] with k h q hq
  obtain ⟨A,h₀,h₁,ha,hh⟩ := h q hq
  have hv : jointPrice A q ≤ 1+jointPrice A q := by omega
  exact ⟨A,h₀,h₁,ha,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv)
    (log_natCast_nonneg _)).trans hh⟩

theorem triangle_second : SecondOrder trianglePrice :=
  criterion triangle (fun _ he => triangle_upper_second he)

def prices (f : Price) (q : ℂ) (k : ℕ) (marked : Bool) : Set ℕ :=
  {n | ∃ A : Finset ℂ, A.card=k ∧ (marked=true → 0∈A ∧ 1∈A) ∧ f A q=n}

def minimum (f : Price) (q : ℂ) (k : ℕ) (marked : Bool) := sInf (prices f q k marked)

theorem SecondOrder.limit (h : SecondOrder f) {q : ℕ → ℂ}
    (hs : ∀ k, Transcendental ℚ (q k)) (marked : ℕ → Bool) :
    Tendsto (fun k : ℕ => (minimum f (q k) k (marked k):ℝ)*log k/k - log (log k))
      atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_ge_atTop 2,h (ε/2) (by positivity)] with k hk hh
  obtain ⟨hl,hu⟩ := hh (q k)
  have hq : q k≠0 := fun he => hs k (he.symm ▸ isAlgebraic_zero)
  obtain ⟨A,h₀,h₁,ha,hA⟩ := hu hq
  let V := prices f (q k) k (marked k)
  have hv : f A (q k)∈V := ⟨A,ha,fun _ => ⟨h₀,h₁⟩,rfl⟩
  have ht : sInf V∈V := Nat.sInf_mem ⟨_,hv⟩
  obtain ⟨B,hb,_,hB⟩ := ht
  have hl' := hl (hs k) B hb
  rw [hB] at hl'
  have hu' := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sInf_le hv))
    (log_natCast_nonneg k)).trans hA
  have hp : 0<(k:ℝ) := by positivity
  rw [Real.dist_eq,sub_zero,abs_lt]
  change -ε<((sInf V:ℕ):ℝ)*log k/k-log (log k) ∧ ((sInf V:ℕ):ℝ)*log k/k-log (log k)<ε
  have ht₁ : log (log k)-ε/2 ≤ ((sInf V:ℕ):ℝ)*log k/k :=
    (le_div_iff₀ hp).mpr (by rw [mul_comm];exact hl')
  have ht₂ : ((sInf V:ℕ):ℝ)*log k/k ≤ log (log k)+ε/2 :=
    (div_le_iff₀ hp).mpr (by rw [mul_comm _ (k:ℝ)];exact hu')
  constructor <;> linarith only [ht₁,ht₂,he]

theorem SecondOrder.fixed (h : SecondOrder f) {q : ℂ} (hs : Transcendental ℚ q)
    (marked : Bool) :
    Tendsto (fun k : ℕ => (minimum f q k marked:ℝ)*log k/k-log (log k))
      atTop (nhds 0) := h.limit (q:=fun _ => q) (fun _ => hs) (fun _ => marked)

end Directions.Critical.ComplexGap.Sharp
