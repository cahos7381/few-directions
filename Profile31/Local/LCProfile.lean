/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCAsymptotic
public import Profile31.Fibres.FibreLimit

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! A common minimisation principle for the three-point test
and several planar isoperimetric quantities. -/

open Real Fibres

def mismatch (q : ℂ) (A : Finset ℂ) :=
  (A.image (·+1) \ A).card+(A.image (q*·) \ A).card

def leastLoss (price : Finset ℂ → ℕ) (k : ℕ) (mark : Bool) :=
  sInf {e : ℕ | ∃ A : Finset ℂ, eligible mark k A ∧ price A=e}

structure Test (q : ℂ) (price : Finset ℂ → ℕ) : Prop where
  lower : ∀ A : Finset ℂ, 2≤A.card →
    Action A (price A) q ∧ ∃ t : ℂ, t≠0 ∧ Step A (4*price A) t
  upper : ∀ A : Finset ℂ, 0∈A → 1∈A → price A ≤ 1 + mismatch q A

theorem test_attained (price : Finset ℂ → ℕ) {k : ℕ} (hk : 2≤k) (mark : Bool) :
    ∃ A : Finset ℂ, eligible mark k A ∧ price A=leastLoss price k mark := by
  obtain ⟨A,hA,_⟩ := minimum_attained ∅ hk mark
  exact Nat.sInf_mem (s:={e : ℕ | ∃ A : Finset ℂ, eligible mark k A ∧ price A=e})
    ⟨_,A,hA,rfl⟩

theorem least_le (price : Finset ℂ → ℕ) {k : ℕ} (mark : Bool) {A : Finset ℂ}
    (hk : A.card=k) (h₀ : 0∈A) (h₁ : 1∈A) : leastLoss price k mark ≤ price A :=
  Nat.sInf_le (s:={e : ℕ | ∃ A : Finset ℂ, eligible mark k A ∧ price A=e})
    ⟨A,⟨hk,fun _ => ⟨h₀,h₁⟩⟩,rfl⟩

def Upper (q : ℂ) := ∀ ε : ℝ, 0<ε → ∀ᶠ k : ℕ in atTop,
  ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
    ((1+mismatch q A:ℕ):ℝ)*(1+log (1+k:ℝ)) ≤ (k:ℝ)*(log (weightedMass q)+ε)

theorem Test.profile {q : ℂ} {price : Finset ℂ → ℕ}
    (hf : Test q price) (hq : q≠0) (hi : IsAlgebraic ℚ q) (hu : Upper q) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => (leastLoss price k (mark k):ℝ)*log k/k)
      atTop (nhds (log (weightedMass q))) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 2,affine_lower hq hi ha 4] with k hk hl
    obtain ⟨A,⟨hA,_⟩,he⟩ := test_attained price hk (mark k)
    obtain ⟨hd,t,ht,hs⟩ := hf.lower A (by omega)
    rw [←he]
    exact hl hA hd ht hs
  intro b hb
  let ε := (b - log (weightedMass q))/2
  have he : 0<ε := by unfold ε;linarith
  filter_upwards [eventually_ge_atTop 2,hu ε he] with k hk hv
  obtain ⟨A,h₀,h₁,ha,hb'⟩ := hv
  have hp : 0<(k:ℝ) := by positivity
  have hl : 0≤log k := log_nonneg (by exact_mod_cast (show 1≤k by omega))
  have hm : log k ≤ 1+log (1+k:ℝ) :=
    (log_le_log hp (le_add_of_nonneg_left zero_le_one)).trans (le_add_of_nonneg_left zero_le_one)
  rw [div_lt_iff₀ hp,mul_comm b]
  have hc := (least_le price (mark k) ha h₀ h₁).trans (hf.upper _ h₀ h₁)
  exact lt_of_le_of_lt ((mul_le_mul (Nat.cast_le.mpr hc) hm hl (by positivity)).trans hb')
    (mul_lt_mul_of_pos_left (by unfold ε;linarith) hp)

end LocalSize

end ComplexGap

end Directions.Critical
