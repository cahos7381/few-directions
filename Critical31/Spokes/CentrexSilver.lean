/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexRate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes.Rate

variable {C : IndexedSpokes} {q : ℝ} (L : C.Rate q)
include L

theorem silver_range (he : q^2=2*q+1) : 2 < q ∧ q < 3 := by
  constructor
  · have := L.pos
    by_contra! h
    nlinarith
  by_contra! h
  nlinarith

theorem silver_double (he : q^2=2*q+1) (i : ℤ) : C.d i = 2 :=
  ((L.layer i).card_bound L.symm).2 (by linarith [L.pos])

theorem silver_shape (he : q^2=2*q+1) (i : ℤ) :
    L.r i = 1 ∧ L.t i = q+1 ∨ L.r i = 1 ∧ L.t i = q-1 ∨
    L.r i = q-1 ∧ L.t i = 1 ∨ L.r i = (q-1)/2 ∧ L.t i = (q-1)/2 := by
  have hp := L.pos
  have hi : q⁻¹ = q-2 := by rw [←one_div,div_eq_iff hp.ne'];linarith
  have hv : L.t i = L.a i*q := by
    rw [t,L.maximum,L.silver_double he,show (2:ℕ)-1=1 by decide,pow_one]
  rcases lt_trichotomy 1 (L.r i) with hr|hr|hr
  · obtain ⟨ha,hr',_⟩ := (L.layer i).skew L.symm hr
    change L.a i=q⁻¹ at ha
    change L.r i=1+q⁻¹ at hr'
    exact Or.inr (Or.inr (Or.inl ⟨by linarith,by rw [hv,ha,inv_mul_cancel₀ hp.ne']⟩))
  · obtain ⟨j,hj,ha⟩ := (L.layer i).equal_param L.symm hr.symm
    change L.a i*q^j=q-1 at ha
    interval_cases j
    · rw [pow_zero,mul_one] at ha
      exact Or.inl ⟨hr.symm,by rw [hv,ha];linarith⟩
    rw [pow_one] at ha
    exact Or.inr (Or.inl ⟨hr.symm,hv.trans ha⟩)
  have hr' : 1 < (C.triple L.size i).rev.r := (one_lt_inv₀ (L.rp _)).mpr hr
  obtain ⟨ha,hr'',_⟩ := (L.layer i).rev.skew L.symm hr'
  change L.a i / L.r i = q⁻¹ at ha
  change (L.r i)⁻¹ = 1+q⁻¹ at hr''
  have h₁ : L.r i=(q-1)/2 := by
    rw [hi,show (1:ℝ)+(q-2)=q-1 by ring] at hr''
    have hm := (inv_eq_iff_eq_inv.mp hr'')
    rw [hm,←one_div,div_eq_div_iff (sub_pos.mpr L.grow).ne' (by norm_num)]
    linarith
  rw [div_eq_iff (L.rp _).ne'] at ha
  exact Or.inr (Or.inr (Or.inr ⟨h₁,by rw [hv,ha,mul_right_comm,inv_mul_cancel₀ hp.ne',one_mul,h₁]⟩))

theorem silver_mem (he : q^2=2*q+1) {i : ℤ} {x : ℝ} (hx : x ∈ C.A i) :
    x = 1 ∨ x=q := by
  obtain ⟨n,hn,rfl⟩ := (L.powers i).repr hx
  change n < C.d i at hn
  rw [L.silver_double he] at hn
  interval_cases n <;> simp

theorem silver_exclude (he : q^2=2*q+1) (i : ℤ) {a b : ℝ} (ha : 0 < a)
    (hb : a < b) (hc : b ≠ q*a)
    (h : code (a • C.p i + b • C.p (i+1)) ∈ C.D) : False := by
  obtain ⟨u,hu,v,hv,heq⟩ := C.gap_ratio i ha (ha.trans hb) h
  rw [div_eq_div_iff (ha.trans hb).ne' (C.pos hv).ne'] at heq
  have hg := lt_mul_of_one_lt_left (ha.trans hb) L.grow
  rcases L.silver_mem he hu with rfl|rfl <;>
    rcases L.silver_mem he hv with rfl|rfl
  · linarith
  · exact hc (by linarith)
  · linarith
  have := mul_lt_mul_of_pos_right hb L.pos
  linarith

theorem silver_rule (i : ℤ) (hr : L.r i=1) (ht : L.t i=q+1) {a : ℝ}
    (ha : a ∈ C.A i) :
    code ((a-L.t (i+1)) • C.p i +
      (L.t (i+1)*(q+1)-L.r (i+1)) • C.p (i+1)) ∈ C.D := by
  have hs := L.large
  have hd := L.sym_sum i (i+1+2) (by omega) (by omega) ha (C.one _)
  rw [one_smul,L.recurrence,show i+1+1=i+2 by omega,L.recurrence i,hr,ht] at hd
  convert hd using 2
  module

theorem silver_not_high (he : q^2=2*q+1) (i : ℤ) (hr : L.r i=1) (ht : L.t i=q+1) :
    False := by
  obtain ⟨h₂,h₃⟩ := L.silver_range he
  have hq := (L.powers i).base_mem (L.many i)
  rcases L.silver_shape he (i+1) with ⟨hr',ht'⟩|⟨hr',ht'⟩|⟨hr',ht'⟩|⟨hr',ht'⟩
  · have hs := L.large
    have hd := L.sym_sum i (i+1+2) (by omega) (by omega) hq (C.one _)
    have hx : q • C.p i + (1:ℝ) • C.p (i+1+2) =
        (q*(q+1)-1) • C.p (i+1) + (1:ℝ) • C.p (i+1+1) := by
      rw [L.recurrence,ht',hr',show i+1+1=i+2 by omega,L.recurrence i,hr,ht]
      module
    rw [hx] at hd
    obtain ⟨u,hu,v,hv,hv'⟩ := C.gap_ratio (i+1) (by nlinarith : 0 < q*(q+1)-1) zero_lt_one hd
    have hv₀ := C.least _ _ hv
    rw [div_one,eq_div_iff (C.pos hv).ne'] at hv'
    have hh := mul_le_mul_of_nonneg_left hv₀ (show 0 ≤ q*(q+1)-1 by nlinarith)
    rcases L.silver_mem he hu with hu'|hu' <;> linarith
  · have hd := L.silver_rule i hr ht hq
    rw [hr',ht'] at hd
    exact L.silver_exclude he i (by linarith) (by linarith) (by linarith) hd
  · have hd := L.silver_rule i hr ht hq
    rw [hr',ht'] at hd
    exact L.silver_exclude he i (by linarith) (by linarith) (by linarith) hd
  · have hd := L.silver_rule i hr ht (C.one _)
    rw [hr',ht'] at hd
    exact L.silver_exclude he i (by linarith) (by linarith) (by linarith) hd

theorem silver_upper (he : q^2=2*q+1) (i : ℤ) :
    L.t i ≤ q-1 ∧ L.u i ≤ q-1 := by
  obtain ⟨h₂,h₃⟩ := L.silver_range he
  rw [u,div_le_iff₀ (L.rp i)]
  rcases L.silver_shape he i with ⟨hr,ht⟩|⟨hr,ht⟩|⟨hr,ht⟩|⟨hr,ht⟩
  · exact (L.silver_not_high he i hr ht).elim
  all_goals rw [ht,hr]; constructor <;> linarith

theorem silver_step (he : q^2=2*q+1) (i : ℤ) :
    C.p (i+2) = -C.p i + (q-1) • C.p (i+1) := by
  have hg := L.grow
  rcases L.silver_shape he i with ⟨hr,ht⟩|⟨hr,ht⟩|⟨hr,ht⟩|⟨hr,ht⟩
  · exact (L.silver_not_high he i hr ht).elim
  · rw [L.recurrence i,hr,ht,neg_smul,one_smul]
  · have hh := L.cross_pos (i-1)
    rw [sub_add_cancel,u,ht,hr,←mul_div_assoc,lt_div_iff₀ (sub_pos.mpr hg)] at hh
    linarith [(L.silver_upper he (i-1)).1]
  · have hh := (L.cross_pos i).trans_le
      (mul_le_mul_of_nonneg_left (L.silver_upper he (i+1)).2 (L.tp i).le)
    rw [ht] at hh
    linarith

theorem silver_impossible (he : q^2=2*q+1) : False := by
  have h₂ : C.p 2 = -C.p 0 + (q-1) • C.p 1 := by simpa using L.silver_step he 0
  have h₃ : C.p 3 = -C.p 1 + (q-1) • C.p 2 := by simpa using L.silver_step he 1
  have h₄ : C.p 4 = -C.p 2 + (q-1) • C.p 3 := by simpa using L.silver_step he 2
  have hs := L.large
  have hh := C.order 0 4 (by omega) (by omega)
  rw [h₄,h₃,h₂] at hh
  simp only [det_add_right,det_neg_right,det_smul_right,det_self] at hh
  have hz : ((q-1)^3-2*(q-1)) * det (C.p 0) (C.p 1) = 0 := by
    linear_combination (q-1)*det (C.p 0) (C.p 1)*he
  linarith

end IndexedSpokes.Rate

end Directions.Critical
