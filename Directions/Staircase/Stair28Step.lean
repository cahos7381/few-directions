module

public import Directions.Staircase.Stair28Ratio

/-!
# The open steps, and the exceptional single period at each jump
-/

@[expose] public section
noncomputable section

open Finset Complex Filter
open scoped Topology Classical

namespace Directions
open Arithmetic Literal Wiring.Sectors
namespace Arithmetic.Stair

variable {P V : Finset ℂ} {K : IntermediateField ℚ ℝ} {n m M k t h q d : ℕ}

local notation "κ" => Real.exp (-Real.eulerMascheroniConstant)
variable {α x r a b δ : ℝ} {f : ℕ → ℕ} {F : Class}

def level (k : ℕ) := κ*(1/(k:ℝ))/2

theorem level_eq (k : ℕ) : level k = κ/(2*k) := by
  unfold level
  ring

theorem level_anti (hk : 0<k) : level (k+1) < level k := by
  unfold level
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
  exact one_div_lt_one_div_of_lt (by positivity) (by simp)

theorem Law.lower (hf : Law f α) (hk : 0<k) (ha : 1≤α) (hb : α≤edge (k+1))
    (hr : r<level k) :
    ∀ᶠ n : ℕ in atTop, r<scaled f n ∨
      ∃ t, α=edge (k+1) ∧ n=(k+1)*t ∧ scaled f n = value n t := by
  have hβ := hb.trans_lt (edge_less (by omega))
  filter_upwards [hf,Stair.lower (by positivity : (0:ℝ)<1/k) hr,
    eventually_ge_atTop 1,enough ha hβ] with n ⟨h,hw,he,_⟩ hL hn hm
  have ht := hw.bounds
  rw [scaled_eq hn (show 0<h by omega) he]
  rcases left hk ha hb hn hw with hl|⟨ha,hs⟩
  · have hc : (n:ℝ)≤k*h := by exact_mod_cast hl
    have hd : (1/(k:ℝ))*n ≤ h := by
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
      exact hc
    exact .inl (hL _ hd (by omega))
  exact .inr ⟨h,ha,hs,rfl⟩

theorem Law.step (hf : Law f α) (hk : 0<k) (ha : edge k < α) (hb : α<edge (k+1)) :
    Tendsto (scaled f) atTop (𝓝 (level k)) := by
  have h₁ := (edge_one hk).trans ha.le
  exact tendsto_order.mpr ⟨fun _ hr =>
    (hf.lower hk h₁ hb.le hr).mono fun _ h =>
      h.resolve_right fun ⟨_,ht,_⟩ => hb.ne ht,
    fun _ hr => hf.upper hk ha hr⟩

theorem jump_period (hk : 0<k) : Allowed (k*t) (budget (edge k) (k*t)) t := by
  refine ⟨k,hk,le_rfl,Nat.le_floor ?_⟩
  rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤2*k),Nat.cast_mul]
  push_cast
  unfold edge
  field_simp
  linarith

theorem value_multiple (hk : 0<k) (ht : 0<t) :
    value (k*t) t = loglog (k*t)*phiRatio t/(2*k) := by
  rw [value,Nat.cast_mul]
  field_simp

theorem Law.single (hf : Law f (edge (k+1))) (hk : 0<k) (hr : r<level k) :
    ∀ᶠ t : ℕ in atTop, r<scaled f ((k+1)*t) ∨
      scaled f ((k+1)*t)=value ((k+1)*t) t := by
  have h := hf.lower hk (edge_one (by omega)) le_rfl hr
  have ht : Tendsto (fun t => (k+1)*t) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun t => Nat.le_mul_of_pos_left t (by omega)) tendsto_id
  apply (ht.eventually h).mono
  rintro t (h|⟨t',-,h',he⟩)
  · exact .inl h
  have : t=t' := Nat.eq_of_mul_eq_mul_left (by omega : 0<k+1) h'
  exact .inr (this.symm ▸ he : scaled f ((k+1)*t)=value ((k+1)*t) t)

theorem Law.jumpUpper (hf : Law f (edge k)) (hk : 0<k) :
    ∀ᶠ t : ℕ in atTop, scaled f (k*t) ≤ value (k*t) t := by
  have ht : Tendsto (fun t => k*t) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun t => Nat.le_mul_of_pos_left t hk) tendsto_id
  filter_upwards [ht.eventually hf,ht.eventually (eventually_ge_atTop 1),
    ht.eventually (loglog_atTop.eventually (eventually_ge_atTop 0))] with t ho hn hl
  exact ho.upper hn hl (jump_period hk)

theorem Law.offStep (hf : Law f (edge (k+1))) (hk : 0<k)
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) (hs : ∀ᶠ j in atTop, ¬(k+1)∣u j) :
    Tendsto (fun j => scaled f (u j)) atTop (𝓝 (level k)) := by
  apply tendsto_order.mpr
  refine ⟨fun r hr => ?_,fun r hr => hu.eventually (hf.upper hk (edge_mono hk) hr)⟩
  filter_upwards [hu.eventually (hf.lower hk (edge_one (by omega)) le_rfl hr),hs] with i h hd
  exact h.resolve_right fun ⟨t,_,he,_⟩ => hd ⟨t,he⟩

end Arithmetic.Stair
end Directions
