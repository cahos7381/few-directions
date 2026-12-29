module

public import Directions.Arithmetic.Arithmetic28Progression

/-!
# All fixed congruence classes at the critical direction ratio

For even n = 2t, fix t = b mod Q. The extra isolated order t competes
with the full interval starting at n. Its best asymptotic contribution
is controlled by the primes excluded from the progression. The upper
extremal limit is c/2 on every such progression.
-/

@[expose] public section

noncomputable section
open Filter
open scoped Topology Classical

namespace Directions

open Arithmetic

namespace Arithmetic

variable {α c r : ℝ} {Q b n h t : ℕ}

theorem scaled_eq (hn : 0<n) (ht : 0<t) (he : 2*degree n (budget α n)=t.totient) :
    scaledDegree α n = (loglog n * phiRatio t) * t / (2*n) := by
  have hd : (2:ℝ)*degree n (budget α n)=t.totient := by exact_mod_cast he
  rw [scaledDegree,mul_assoc,phiRatio_mul ht,←hd]
  field_simp

theorem scaled_half_eq (ht : 0<t) (he : 2*degree (2*t) (budget α (2*t))=t.totient) :
    scaledDegree α (2*t) = loglog (2*t) * phiRatio t /4 := by
  rw [scaled_eq (by omega) ht he]
  push_cast
  field_simp
  ring

theorem MertensInput.large_order (hm : MertensInput c) (hc : 0<c) (hr : r<c/2) :
    ∀ᶠ n : ℕ in atTop, ∀ α : ℝ, ∀ t, n≤t → t≤2*n →
      2*degree n (budget α n)=t.totient → r<scaledDegree α n := by
  obtain ⟨a,ha,hac⟩ := exists_between (max_lt hc (show 2*r<c by linarith))
  have ha' := (le_max_left ..).trans_lt ha
  have hr' := (le_max_right ..).trans_lt ha
  filter_upwards [hm.lower ha'.le hac,eventually_ge_atTop 1] with n hn hp
  intro α t ht ht' he
  have hq : 0<t := by omega
  have hs := hn t hq ht'
  rw [scaled_eq hp hq he,lt_div_iff₀ (by positivity)]
  have hnt : (n:ℝ)≤t := by exact_mod_cast ht
  linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_left hnt ha'.le,
    mul_lt_mul_of_pos_right hr' (show (0:ℝ)<n by positivity)]

theorem along_frequently {p : ℕ → Prop} (hQ : 0<Q)
    (hp : ∃ᶠ t : ℕ in atTop, t≡b [MOD Q] ∧ p t) :
    ∃ᶠ j : ℕ in atTop, p (b+Q*j) := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨t,ht,htb,he⟩ := frequently_atTop.mp hp (b+Q*N)
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (by omega : b≤t)).mp htb.symm
  have hr : t=b+Q*j := by omega
  exact ⟨j,Nat.le_of_mul_le_mul_left (by omega : Q*N≤Q*j) hQ,hr ▸ he⟩

theorem along_even (hQ : 0<Q) (b : ℕ) :
    Tendsto (fun j : ℕ => 2*(b+Q*j)) atTop atTop :=
  tendsto_atTop_mono (f:=id) (fun j => by
    have := Nat.le_mul_of_pos_left j hQ
    change j≤2*(b+Q*j)
    omega) tendsto_id

theorem twice_atTop : Tendsto (fun j : ℕ => 2*j) atTop atTop :=
  tendsto_atTop_mono (f:=id) (fun j => by change j≤2*j;omega) tendsto_id

def evenDegree (Q b j : ℕ) : ℝ := scaledDegree (3/2) (2*(b+Q*j))

def criticalConstant (c : ℝ) (Q b : ℕ) : ℝ :=
  min (c/2) (c/(4*phiRatio (excluded Q b)))

theorem MertensInput.residue_lower (hm : MertensInput c) (hc : 0<c) (hQ : 0<Q)
    (hr : r<criticalConstant c Q b) :
    ∀ᶠ j : ℕ in atTop, r<evenDegree Q b j := by
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hr
  have hR := excluded_pos Q b
  have hv := phiRatio_pos hR
  rw [lt_div_iff₀ (by positivity)] at h2
  obtain ⟨a,ha,hac⟩ := exists_between (max_lt hc h2)
  have ha' := (le_max_left ..).trans_lt ha
  have hr' := (le_max_right ..).trans_lt ha
  have ht := along_even hQ b
  filter_upwards [ht.eventually (hm.large_order hc h1),
    ht.eventually (optimal_eventual (by norm_num : (1:ℝ)≤3/2) (by norm_num)),
    ht.eventually (hm.lower_range ha' hac hR)] with j hlarge ho hsmall
  let t := b+Q*j
  obtain ⟨hn,_,h,hw,he,_⟩ := ho
  change 0<2*t at hn
  change 2*degree (2*t) (budget (3/2) (2*t))=h.totient at he
  unfold evenDegree
  rcases (critical_window (2*t) h).mp hw with ⟨hl,hu⟩|hh
  · exact hlarge _ h hl (by omega) he
  have heq : h=t := by omega
  subst h
  have hp : 0<t := by omega
  have hb : t≡b [MOD Q] := Nat.add_mul_mod_self_left ..
  let R := excluded Q b
  have hsm := hsmall (R*t) (Nat.mul_pos hR hp)
    (Nat.mul_le_mul_left _ (by omega : t≤2*t))
  rw [phiRatio_coprime (excluded_coprime hb)] at hsm
  rw [scaled_half_eq hp he]
  apply lt_of_mul_lt_mul_left _ hv.le
  change a≤loglog (2*t)*(phiRatio (excluded Q b)*phiRatio t) at hsm
  linarith

theorem MertensInput.residue_low_subsequence (hm : MertensInput c) (hc : 0<c) (hQ : 0<Q)
    (hr : c/(4*phiRatio (excluded Q b))<r) :
    ∃ᶠ j : ℕ in atTop, evenDegree Q b j≤r := by
  have hv := phiRatio_pos (excluded_pos Q b)
  rw [div_lt_iff₀ (by positivity)] at hr
  apply along_frequently (p:=fun t => scaledDegree (3/2) (2*t)≤r) hQ (b:=b)
  have ho := twice_atTop.eventually
    (optimal_eventual (by norm_num : (1:ℝ)≤3/2) (by norm_num))
  apply ((hm.progression_low hc hr hQ b).and_eventually ho).mono
  rintro t ⟨⟨hb,he⟩,hopt⟩
  refine ⟨hb,(hopt.upper ((critical_window (2*t) t).mpr (.inr rfl))).trans ?_⟩
  have ht : 0<t := by have : 0<2*t := hopt.1;omega
  rw [div_le_iff₀ (by positivity)]
  push_cast
  have hu : loglog (2*t)*phiRatio t≤4*r := by
    apply le_of_mul_le_mul_left _ hv
    linarith
  linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) t)]

theorem MertensInput.residue_high_subsequence (hm : MertensInput c) (hc : 0<c)
    (hQ : 0<Q) (b : ℕ) (hr : r<c/2) :
    ∃ᶠ j : ℕ in atTop, r≤evenDegree Q b j := by
  apply along_frequently (p:=fun t => r≤scaledDegree (3/2) (2*t)) hQ (b:=b)
  let w := phiRatio ((b+Q)*(Q+1))
  have hw : 0<w := phiRatio_pos (by positivity)
  have ho := optimal_eventual (by norm_num : (1:ℝ)≤3/2) (by norm_num)
  have he := twice_atTop.eventually ((hm.large_order hc hr).and
    (ho.and (loglog_atTop.eventually (eventually_ge_atTop (4*r/w)))))
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  apply frequently_atTop.mpr
  intro M
  obtain ⟨t,ht,hb,hφ⟩ := progression_high hQ b (max N M)
  obtain ⟨hlarge,⟨hn,hL,h,hh,hd,_⟩,hu⟩ := hN t (by omega)
  refine ⟨t,by omega,hb,?_⟩
  rcases (critical_window (2*t) h).mp hh with ⟨hl,hs⟩|he
  · exact (hlarge _ h hl (by omega) hd).le
  have heq : h=t := by omega
  subst h
  change 0≤loglog (2*t) at hL
  change 4*r/w≤loglog (2*t) at hu
  rw [div_le_iff₀ hw] at hu
  rw [scaled_half_eq (by change 0<2*t at hn;omega : 0<t) hd]
  change w≤phiRatio t at hφ
  linarith [mul_le_mul_of_nonneg_left hφ hL]

end Arithmetic

/-- Every even arithmetic progression has an explicit lower and upper
extremal limit. The progression is n = 2 (b+Qj). -/
theorem jamison_degree_residue {c : ℝ} (hm : MertensInput c) (hc : 0<c)
    {Q : ℕ} (hQ : 0<Q) (b : ℕ) :
    liminf (evenDegree Q b) atTop = criticalConstant c Q b ∧
    limsup (evenDegree Q b) atTop = c/2 := by
  have hs := along_even hQ b
  have hl : ∀ᶠ j : ℕ in atTop, 0≤evenDegree Q b j :=
    (hs.eventually (optimal_eventual (by norm_num : (1:ℝ)≤3/2)
      (by norm_num))).mono fun _ h => h.nonneg
  have hu : ∀ᶠ j : ℕ in atTop, evenDegree Q b j≤c :=
    (hs.eventually (hm.critical_upper hc (by linarith : c/2<c))).mono fun _ h => h.le
  have hcob := isCoboundedUnder_ge_of_eventually_le atTop hu
  have hcob' := isCoboundedUnder_le_of_eventually_le atTop hl
  refine ⟨le_antisymm (le_min ?_ ?_) ?_,le_antisymm ?_ ?_⟩
  · apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    have hf : ∀ᶠ j : ℕ in atTop, evenDegree Q b j ≤ r :=
      (hs.eventually (hm.critical_upper hc hr)).mono fun _ h => h.le
    exact liminf_le_of_frequently_le hf.frequently ⟨0,hl⟩
  · apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    exact liminf_le_of_frequently_le (hm.residue_low_subsequence hc hQ hr) ⟨0,hl⟩
  · apply le_of_forall_lt_imp_le_of_dense
    intro r hr
    exact le_liminf_of_le hcob ((hm.residue_lower hc hQ hr).mono fun _ h => h.le)
  · apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    apply limsup_le_of_le hcob'
    exact (hs.eventually (hm.critical_upper hc hr)).mono fun _ h => h.le
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  exact le_limsup_of_frequently_le (hm.residue_high_subsequence hc hQ b hr) ⟨c,hu⟩

/-- At the critical budget, the lower limit for the even sizes 0, 2, 4
modulo six is c/4, 3c/8, 3c/8. All odd sizes converge to c/2. -/
theorem jamison_degree_mod_six {c : ℝ} (hm : MertensInput c) (hc : 0<c) :
    liminf (evenDegree 3 0) atTop = c/4 ∧
    liminf (evenDegree 3 1) atTop = 3*c/8 ∧
    liminf (evenDegree 3 2) atTop = 3*c/8 ∧
    Tendsto (fun j : ℕ => scaledDegree (3/2) (2*j+1)) atTop (𝓝 (c/2)) := by
  have h (b : ℕ) := (jamison_degree_residue hm hc (by decide : 0<3) b).1
  refine ⟨?_,?_,?_,hm.critical_odd hc⟩
  · rw [h,criticalConstant,show excluded 3 0=1 by norm_num [excluded,Nat.prime_three.primeFactors,Finset.filter_singleton],phiRatio]
    norm_num
    linarith
  · rw [h,criticalConstant,show excluded 3 1=3 by norm_num [excluded,Nat.prime_three.primeFactors,Finset.filter_singleton],phiRatio,
      show Nat.totient 3=2 by decide]
    norm_num
    rw [min_eq_right (by linarith)]
    ring
  rw [h,criticalConstant,show excluded 3 2=3 by norm_num [excluded,Nat.prime_three.primeFactors,Finset.filter_singleton],phiRatio,
    show Nat.totient 3=2 by decide]
  norm_num
  rw [min_eq_right (by linarith)]
  ring

namespace Arithmetic

theorem exact_budget_degree : ∀ᶠ n : ℕ in atTop,
    2*degree n n=n.totient ∧ scaledDegree 1 n=loglog n*phiRatio n/2 := by
  filter_upwards [optimal_eventual (by norm_num : (1:ℝ)≤1) (by norm_num)] with n ho
  obtain ⟨hn,_,t,ht,he,_⟩ := ho
  have h1 : budget 1 n=n := by simp [budget]
  rw [h1] at ht
  have ht' : t=n := by unfold Window at ht;omega
  subst t
  refine ⟨by rwa [h1] at he,?_⟩
  rw [scaled_eq hn hn he]
  field_simp

theorem MertensInput.endpoint_low {c r : ℝ} (hm : MertensInput c) (hc : 0<c) (hr : c/2<r) :
    ∃ᶠ n : ℕ in atTop, scaledDegree 1 n≤r := by
  apply ((hm.frequently hc (by linarith : c<2*r)).and_eventually exact_budget_degree).mono
  rintro n ⟨⟨hn,hp⟩,_,he⟩
  rw [he]
  have ht := mul_le_mul_of_nonneg_right
    (loglog_mono hn (by omega : n≤2*n)) (phiRatio_nonneg n)
  linarith

end Arithmetic

/-- At budget n the normalized least degree is unbounded along primes. -/
theorem jamison_degree_unbounded (r : ℝ) :
    ∃ᶠ n : ℕ in atTop, n.Prime ∧ r<scaledDegree 1 n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (exact_budget_degree.and
    ((loglog_atTop.eventually (eventually_gt_atTop (4*r))).and
     (loglog_atTop.eventually (eventually_ge_atTop 0))))
  apply frequently_atTop.mpr
  intro M
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max N M)
  obtain ⟨⟨_,he⟩,hl,hL⟩ := hN p (by omega)
  have hφ : (1:ℝ)/2≤phiRatio p := by
    rw [phiRatio,Nat.totient_prime hprime,le_div_iff₀
      (show (0:ℝ)<p by exact_mod_cast hprime.pos),Nat.cast_sub hprime.one_lt.le,Nat.cast_one]
    linarith [show (2:ℝ)≤p by exact_mod_cast hprime.two_le]
  exact ⟨p,by omega,hprime,by rw [he];linarith [mul_le_mul_of_nonneg_left hφ hL]⟩

theorem jamison_degree_endpoint {c : ℝ} (hm : MertensInput c) (hc : 0<c) :
    liminf (scaledDegree 1) atTop=c/2 := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0≤scaledDegree 1 n :=
    (optimal_eventual (by norm_num) (by norm_num)).mono fun _ h => h.nonneg
  have hcob : IsCoboundedUnder (·≥·) atTop (scaledDegree 1) := by
    refine ⟨c,?_⟩
    intro x hx
    obtain ⟨_,hu,hl⟩ := ((hm.endpoint_low hc (by linarith : c/2<c)).and_eventually
      (show ∀ᶠ n : ℕ in atTop, x≤scaledDegree 1 n from hx)).exists
    exact hl.trans hu
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    exact liminf_le_of_frequently_le (hm.endpoint_low hc hr) ⟨0,hpos⟩
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  apply le_liminf_of_le hcob
  filter_upwards [hm.floor_lower hc (by norm_num : (1:ℝ)≤1) (by norm_num)
    (by norm_num : (0:ℝ)<1) (by linarith : r<c*1/2),eventually_ge_atTop 1] with n hn hn'
  exact (hn (start_subcritical (by norm_num) (by norm_num) hn')).le

end Directions
