module

public import Directions.Arithmetic.Arithmetic28Mertens

/-!
# Scaling the exact two-interval formula

The intervals for the Euler totient have left endpoints n and n/2.
A lower bound at the left endpoint and an upper bound from any short
interval immediately to its right give matching asymptotic constants.
-/

@[expose] public section

noncomputable section
open Filter
open scoped Topology Classical

namespace Directions.Arithmetic

variable {α c x δ r : ℝ} {n t : ℕ}

/-- Defined by the geometric optimization, rather than the arithmetic formula. -/
def degree (n M : ℕ) : ℕ := sInf {d : ℕ | HasBudget FieldCount n M d}

def budget (α : ℝ) (n : ℕ) : ℕ := ⌊α*n⌋₊

def scaledDegree (α : ℝ) (n : ℕ) : ℝ := loglog n * degree n (budget α n) / n

def Optimal (α : ℝ) (n : ℕ) : Prop :=
  0<n ∧ 0≤loglog n ∧ ∃ h, Window n (budget α n) h ∧
    2*degree n (budget α n)=h.totient ∧
    ∀ t, Window n (budget α n) t → h.totient≤t.totient

theorem budget_limits (hα : 1≤α) (hβ : α≤751/500) (n : ℕ) :
    n ≤ budget α n ∧ 500*budget α n ≤ 751*n := by
  have ha : 0≤α := by linarith
  have hl : (budget α n:ℝ) ≤ α*n := Nat.floor_le (by positivity)
  have hu : 500*(budget α n:ℝ) ≤ 751*n := by
    linarith [mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α:=ℝ) n)]
  exact ⟨Nat.le_floor (le_mul_of_one_le_left (by positivity) hα),by exact_mod_cast hu⟩

theorem optimal_eventual (hα : 1≤α) (hβ : α≤751/500) :
    ∀ᶠ n : ℕ in atTop, Optimal α n := by
  obtain ⟨N,H⟩ := jamison_least_degree
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1,
    loglog_atTop.eventually (eventually_ge_atTop 0)] with n hn hp hL
  obtain ⟨hl,hu⟩ := budget_limits hα hβ n
  obtain ⟨h,hw,hmin,he,_,hd,_⟩ := H n (budget α n) hn hl hu
  exact ⟨hp,hL,h,hw,by rw [degree,hd.csInf_eq,he],hmin⟩

theorem Optimal.nonneg (ho : Optimal α n) : 0≤scaledDegree α n := by
  have := ho.2.1
  unfold scaledDegree
  positivity

theorem Optimal.upper (ho : Optimal α n) (hw : Window n (budget α n) t) :
    scaledDegree α n ≤ (loglog n * phiRatio t) * t / (2*n) := by
  obtain ⟨hn,hL,h,_,he,hmin⟩ := ho
  have ht : 0<t := by have := hw.bounds;omega
  have hpol : (2:ℝ)*degree n (budget α n)≤t.totient := by
    exact_mod_cast he.le.trans (hmin _ hw)
  rw [scaledDegree,mul_assoc,phiRatio_mul ht,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hpol (show 0≤(n:ℝ)*loglog n by positivity)]

/-- Every admissible order is at least x n. -/
def Starts (α x : ℝ) (n : ℕ) : Prop :=
  ∀ t : ℕ, Window n (budget α n) t → x*n≤t

/-- A whole interval of orders starts at x n. -/
def Room (α x δ : ℝ) (n : ℕ) : Prop :=
  ∀ t : ℕ, x*n≤t → (t:ℝ)≤(x+δ)*n → Window n (budget α n) t

theorem start_half (α : ℝ) (n : ℕ) : Starts α (1/2) n := by
  intro t ht
  have : (n:ℝ)≤2*t := by exact_mod_cast ht.bounds.1
  linarith

theorem start_one (hh : 2*budget α n < 3*n) : Starts α 1 n := by
  intro t ht
  have : n≤t := by unfold Window at ht;omega
  rw [one_mul]
  exact_mod_cast this

theorem start_subcritical (hα : 1≤α) (hβ : α<3/2) (hn : 0<n) : Starts α 1 n := by
  apply start_one
  have ha : 0<α := by linarith
  have hl : (budget α n:ℝ) ≤ α*n := Nat.floor_le (by positivity)
  have hu : (2:ℝ)*budget α n < 3*n := by
    linarith [mul_lt_mul_of_pos_right hβ (show (0:ℝ)<n by positivity)]
  exact_mod_cast hu

theorem start_odd (hn : Odd n) : Starts (3/2) 1 n := by
  apply start_one
  have hl : (budget (3/2) n:ℝ) ≤ (3/2)*n := Nat.floor_le (by positivity)
  have hu : (2:ℝ)*budget (3/2) n ≤ 3*n := by linarith
  have hx : 2*budget (3/2) n ≤ 3*n := by exact_mod_cast hu
  rw [Nat.odd_iff] at hn
  omega

theorem room_one (α : ℝ) (n : ℕ) : Room α 1 (α-1) n := by
  intro t hm ht
  rw [one_mul] at hm
  rw [show (1:ℝ)+(α-1)=α by ring] at ht
  exact .inl ⟨by exact_mod_cast hm,Nat.le_floor ht⟩

theorem room_half (α : ℝ) (n : ℕ) : Room α (1/2) (α/3-1/2) n := by
  intro t hm ht
  have hn : (n:ℝ)≤2*t := by linarith
  refine .inr ⟨by exact_mod_cast hn,Nat.le_floor ?_⟩
  push_cast
  linarith

theorem MertensInput.floor_lower (hm : MertensInput c) (hc : 0<c)
    (hα : 1≤α) (hβ : α≤751/500) (hx : 0<x) (hr : r<c*x/2) :
    ∀ᶠ n : ℕ in atTop, Starts α x n → r < scaledDegree α n := by
  have hl : max 0 (2*r/x) < c := max_lt hc ((div_lt_iff₀ hx).mpr (by linarith))
  obtain ⟨a,ha,ha'⟩ := exists_between hl
  have ha0 := (le_max_left ..).trans_lt ha
  have hr' := (div_lt_iff₀ hx).mp ((le_max_right ..).trans_lt ha)
  filter_upwards [optimal_eventual hα hβ,hm.lower ha0.le ha'] with n ho hu
  intro hs
  obtain ⟨hn,hL,h,hw,he,_⟩ := ho
  have h1 := hw.bounds
  have h2 := (budget_limits hα hβ n).2
  have h3 : 0<h := by omega
  have hm' := mul_le_mul_of_nonneg_right (hu h h3 (by omega)) (Nat.cast_nonneg (α:=ℝ) h)
  rw [mul_assoc,phiRatio_mul h3] at hm'
  have hdeg : (2:ℝ)*degree n (budget α n)=h.totient := by exact_mod_cast he
  rw [←hdeg] at hm'
  rw [scaledDegree,lt_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (hs _ hw) ha0.le,
    mul_lt_mul_of_pos_right hr' (show (0:ℝ)<n by positivity)]

theorem MertensInput.floor_upper (hm : MertensInput c) (hc : 0<c)
    (hα : 1≤α) (hβ : α≤751/500) (hx : 0<x) (hδ : 0<δ) (hr : c*x/2<r) :
    ∀ᶠ n : ℕ in atTop, Room α x δ n → scaledDegree α n < r := by
  obtain ⟨a,hca,ha⟩ := exists_between (show c < 2*r/x from
    (lt_div_iff₀ hx).mpr (by linarith))
  have ha0 := hc.trans hca
  have hd : 0<2*r/a-x := sub_pos.mpr ((lt_div_iff₀ ha0).mpr
    (by linarith [(lt_div_iff₀ hx).mp ha]))
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hδ hd)
  have hroom := (lt_min_iff.mp hb').1
  have hslack : a*(x+b)<2*r := by
    have h := (lt_min_iff.mp hb').2
    have h' : x+b < 2*r/a := by linarith
    linarith [(lt_div_iff₀ ha0).mp h']
  filter_upwards [optimal_eventual hα hβ,hm.near hc hca hx hb] with n ho he
  intro hs
  obtain ⟨t,ht,ht',hu⟩ := he
  have ht'' : (t:ℝ)≤(x+δ)*n := by
    linarith [mul_le_mul_of_nonneg_right hroom.le (Nat.cast_nonneg (α:=ℝ) n)]
  have hn := ho.1
  apply (ho.upper (hs t ht ht'')).trans_lt
  rw [div_lt_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_left ht' ha0.le,
    mul_lt_mul_of_pos_right hslack (show (0:ℝ)<n by positivity)]

end Directions.Arithmetic
