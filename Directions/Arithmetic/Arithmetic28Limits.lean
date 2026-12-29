module

public import Directions.Arithmetic.Arithmetic28Scale

/-!
# A transition at the ratio 3/2

The only analytic number-theory assumption is MertensInput c. Away
from the endpoint 1 and the critical ratio 3/2 the normalized least
degree has an ordinary limit. At 3/2 the second interval is empty for
odd sizes and a singleton for even sizes.
-/

@[expose] public section

noncomputable section
open Filter
open scoped Topology Classical

namespace Directions

open Arithmetic

namespace Arithmetic

variable {α c a r : ℝ} {m n : ℕ}

theorem loglog_mono (hm : 2≤m) (hn : m≤n) : loglog m ≤ loglog n := by
  have hp : (1:ℝ)<m := by exact_mod_cast hm
  exact Real.log_le_log (Real.log_pos hp)
    (Real.log_le_log (by positivity) (by exact_mod_cast hn))

theorem MertensInput.frequently (hm : MertensInput c) (hc : 0<c) (ha : c<a) :
    ∃ᶠ t : ℕ in atTop, 2≤t ∧ loglog (2*t)*phiRatio t ≤ a := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hm.near hc ha (by norm_num : (0:ℝ)<1/4) (by norm_num : (0:ℝ)<1/4))
  apply frequently_atTop.mpr
  intro M
  let k := max 2 (max N M)
  obtain ⟨t,ht,ht',ht''⟩ := hN (4*k) (by unfold k;omega)
  push_cast at ht ht'
  have hk : k≤t := by exact_mod_cast (show (k:ℝ)≤t by linarith)
  have hk' : 2*t≤4*k := by exact_mod_cast (show (2:ℝ)*t≤4*k by linarith)
  refine ⟨t,by unfold k at hk;omega,by unfold k at hk;omega,?_⟩
  exact (mul_le_mul_of_nonneg_right (loglog_mono (by unfold k at hk;omega) hk')
    (phiRatio_nonneg _)).trans ht''

theorem critical_window (n t : ℕ) :
    Window n (budget (3/2) n) t ↔
      (n≤t ∧ 2*t≤3*n) ∨ n=2*t := by
  have hl : (budget (3/2) n:ℝ) ≤ (3/2)*n := Nat.floor_le (by positivity)
  have hu : (2:ℝ)*budget (3/2) n ≤ 3*n := by linarith
  have hx : 2*budget (3/2) n ≤ 3*n := by exact_mod_cast hu
  constructor
  · intro h
    unfold Window at h
    omega
  rintro (⟨hn,ht⟩|rfl)
  · have ht' : (2:ℝ)*t≤3*n := by exact_mod_cast ht
    exact .inl ⟨hn,Nat.le_floor (by linarith)⟩
  exact .inr ⟨le_rfl,Nat.le_floor (by push_cast;linarith)⟩

theorem MertensInput.critical_lower (hm : MertensInput c) (hc : 0<c) (hr : r<c/4) :
    ∀ᶠ n : ℕ in atTop, r < scaledDegree (3/2) n := by
  have h := hm.floor_lower hc (by norm_num : (1:ℝ)≤3/2) (by norm_num)
    (by norm_num : (0:ℝ)<1/2) (by linarith : r<c*(1/2)/2)
  exact h.mono fun n hn => hn (start_half _ _)

theorem MertensInput.critical_upper (hm : MertensInput c) (hc : 0<c) (hr : c/2<r) :
    ∀ᶠ n : ℕ in atTop, scaledDegree (3/2) n < r := by
  have h := hm.floor_upper hc (by norm_num : (1:ℝ)≤3/2) (by norm_num)
    (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<3/2-1) (by linarith : c*1/2<r)
  exact h.mono fun n hn => hn (room_one _ _)

theorem MertensInput.critical_odd (hm : MertensInput c) (hc : 0<c) :
    Tendsto (fun j : ℕ => scaledDegree (3/2) (2*j+1)) atTop (𝓝 (c/2)) := by
  have ht : Tendsto (fun j : ℕ => 2*j+1) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun j => by change j≤2*j+1;omega) tendsto_id
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have h := hm.floor_lower hc (by norm_num : (1:ℝ)≤3/2) (by norm_num)
      (by norm_num : (0:ℝ)<1) (by linarith : r<c*1/2)
    exact (ht.eventually h).mono fun j hj => hj (start_odd ⟨j,rfl⟩)
  exact fun r hr => ht.eventually (hm.critical_upper hc hr)

theorem MertensInput.critical_low_subsequence (hm : MertensInput c) (hc : 0<c)
    (hr : c/4<r) :
    ∃ᶠ t : ℕ in atTop, scaledDegree (3/2) (2*t) ≤ r := by
  have ht : Tendsto (fun j : ℕ => 2*j) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun j => by change j≤2*j;omega) tendsto_id
  have ho := ht.eventually (optimal_eventual (by norm_num : (1:ℝ)≤3/2) (by norm_num))
  apply ((hm.frequently hc (by linarith : c<4*r)).and_eventually ho).mono
  rintro t ⟨⟨ht,he⟩,hopt⟩
  have hwin := (critical_window (2*t) t).mpr (.inr rfl)
  apply (hopt.upper hwin).trans
  rw [div_le_iff₀ (by positivity)]
  norm_cast
  push_cast
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) t)]

end Arithmetic

/-- Uniform limits away from the transition under the factorial form
of Mertens' theorem. The classical value of c is exp (−γ). -/
theorem jamison_degree_limits {c : ℝ} (hm : MertensInput c) (hc : 0<c) :
    (∀ α : ℝ, 1<α → α<3/2 → Tendsto (scaledDegree α) atTop (𝓝 (c/2))) ∧
    (∀ α : ℝ, 3/2<α → α≤751/500 → Tendsto (scaledDegree α) atTop (𝓝 (c/4))) := by
  constructor
  · intro α hα hβ
    have hβ' : α≤751/500 := by linarith
    apply tendsto_order.mpr
    constructor
    · intro r hr
      filter_upwards [hm.floor_lower hc hα.le hβ' (by norm_num : (0:ℝ)<1)
        (by linarith : r<c*1/2),eventually_ge_atTop 1] with n hn hn'
      exact hn (start_subcritical hα.le hβ hn')
    intro r hr
    have h := hm.floor_upper hc hα.le hβ' (by norm_num : (0:ℝ)<1)
      (by linarith : 0<α-1) (by linarith : c*1/2<r)
    exact h.mono fun n hn => hn (room_one _ _)
  intro α hα hβ
  have hα' : 1≤α := by linarith
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have h := hm.floor_lower hc hα' hβ (by norm_num : (0:ℝ)<1/2)
      (by linarith : r<c*(1/2)/2)
    exact h.mono fun n hn => hn (start_half _ _)
  intro r hr
  have h := hm.floor_upper hc hα' hβ (by norm_num : (0:ℝ)<1/2)
    (by linarith : 0<α/3-1/2) (by linarith : c*(1/2)/2<r)
  exact h.mono fun n hn => hn (room_half _ _)

/-- At 3/2 the full sequence has two distinct extremal limits.
The odd subsequence converges to the larger value. -/
theorem jamison_degree_critical {c : ℝ} (hm : MertensInput c) (hc : 0<c) :
    liminf (scaledDegree (3/2)) atTop = c/4 ∧
    limsup (scaledDegree (3/2)) atTop = c/2 ∧
    Tendsto (fun j : ℕ => scaledDegree (3/2) (2*j+1)) atTop (𝓝 (c/2)) := by
  have h1 : ∀ᶠ n : ℕ in atTop, 0 ≤ scaledDegree (3/2) n :=
    (optimal_eventual (by norm_num) (by norm_num)).mono fun _ h => h.nonneg
  have h2 : ∀ᶠ n : ℕ in atTop, scaledDegree (3/2) n ≤ c :=
    (hm.critical_upper hc (by linarith : c/2<c)).mono fun _ h => h.le
  have ho := hm.critical_odd hc
  refine ⟨le_antisymm ?_ ?_,le_antisymm ?_ ?_,ho⟩
  · apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    apply liminf_le_of_frequently_le _ ⟨0,h1⟩
    apply frequently_atTop.mpr
    intro N
    obtain ⟨t,ht,he⟩ := frequently_atTop.mp (hm.critical_low_subsequence hc hr) N
    exact ⟨2*t,by omega,he⟩
  · apply le_of_forall_lt_imp_le_of_dense
    intro r hr
    exact le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop h2)
      ((hm.critical_lower hc hr).mono fun _ h => h.le)
  · apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop h1)
      ((hm.critical_upper hc hr).mono fun _ h => h.le)
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  apply le_limsup_of_frequently_le _ ⟨c,h2⟩
  apply frequently_atTop.mpr
  intro N
  obtain ⟨j,hj,he⟩ := frequently_atTop.mp (ho.eventually_const_le hr).frequently N
  exact ⟨2*j+1,by omega,he⟩

end Directions
