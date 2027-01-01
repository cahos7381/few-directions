/-
Few Directions Project. Apache-2.0.
Adapted from the project's CentrexGolden proof, with four-ray hypotheses where needed.
-/
module

public import Atlas31.Repeated.SmallRate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes.SmallRate

variable {C : IndexedSpokes} {q : ℝ} (L : C.SmallRate q)
include L

theorem golden_data (he : q^2 = q+1) (i : ℤ) :
    QPower q (L.r i) ∧ QPower q (L.t i) ∧ L.a i*q ≤ 1 ∧ L.a i*q ≤ L.r i := by
  have hp := L.pos
  have hg := L.grow
  have hi : q-1 = q⁻¹ := by rw [←one_div,eq_div_iff hp.ne'];linarith
  suffices QPower q (L.r i) ∧ QPower q (L.a i) ∧ L.a i*q ≤ 1 ∧ L.a i*q ≤ L.r i by
    obtain ⟨hr,ha,hu,hv⟩ := this
    rw [t,L.maximum]
    exact ⟨hr,ha.mul (QPower.pow _ _),hu,hv⟩
  rcases lt_trichotomy 1 (L.r i) with hr|hr|hr
  · obtain ⟨ha,hq,_⟩ := (L.layer i).skew L.symm hr
    change L.a i = q⁻¹ at ha
    change L.r i = 1+q⁻¹ at hq
    have hm : L.r i = q := by rw [hq,←hi];ring
    rw [hm,ha,inv_mul_cancel₀ hp.ne']
    exact ⟨QPower.base _,(QPower.base _).inv hp,le_rfl,hg.le⟩
  · obtain ⟨j,hj,ha⟩ := (L.layer i).equal_param L.symm hr.symm
    change L.a i*q^j = q-1 at ha
    rw [hi] at ha
    have hb : L.a i*q^(j+1)=1 := by
      rw [pow_succ,←mul_assoc,ha,inv_mul_cancel₀ hp.ne']
    have hc : L.a i*q ≤ 1 := by
      have h := pow_le_pow_right₀ hg.le (show 1 ≤ j+1 by omega)
      rw [pow_one] at h
      exact (mul_le_mul_of_nonneg_left h (L.ap i).le).trans_eq hb
    rw [←hr]
    exact ⟨QPower.one _,⟨j+1,0,by rw [hb,pow_zero]⟩,hc,hc⟩
  have hr' : 1 < (C.triple L.size i).rev.r := (one_lt_inv₀ (L.rp _)).mpr hr
  obtain ⟨ha,hq,_⟩ := (L.layer i).rev.skew L.symm hr'
  change L.a i/L.r i = q⁻¹ at ha
  change (L.r i)⁻¹ = 1+q⁻¹ at hq
  have hm : L.r i = q⁻¹ := by
    rw [←inv_eq_iff_eq_inv,hq,←hi]
    ring
  have hv : L.a i*q = L.r i := by
    rw [div_eq_iff (L.rp i).ne'] at ha
    rw [ha,mul_right_comm,inv_mul_cancel₀ hp.ne',one_mul]
  have hpw : QPower q (L.r i) := hm ▸ (QPower.base _).inv hp
  rw [div_eq_iff (L.rp i).ne'] at ha
  exact ⟨hpw,ha.symm ▸ ((QPower.base _).inv hp).mul hpw,hv.le.trans hr.le,hv.le⟩

theorem far_four (i : ℤ) (h : C.d (i+2) = 4) : L.r i < 1 := by
  rcases lt_trichotomy (L.r i) 1 with hr|hr|hr
  · exact hr
  · have he : (C.triple L.size i).rev.r = 1 :=
      (congrArg Inv.inv hr).trans inv_one
    have hi : C.d (i+2) ≤ 3 := (L.layer i).rev.equal_card L.symm he
    omega
  · have hi : C.d (i+2) = 2 := ((L.layer i).skew L.symm hr).2.2
    omega

/-- The only possible case of equality in the bound on the adjacent
coefficient would force a quadruple spoke with the wrong side ratio. -/
theorem golden_obstruction (hfour : 4 ≤ C.s) (he : q^2 = q+1) (i : ℤ)
    (ht : L.t i ≤ 1) (hr : L.t i ≤ L.r i) : False := by
  let m := C.d (i+2)-2
  have hm : m ≤ 2 := by have := L.width (i+2); unfold m;omega
  have he' : m+1 = C.d (i+2)-1 := by have := L.many (i+2);unfold m;omega
  have hz : q^(m+1) ∈ C.A (i+2) := by
    apply (L.powers _).pow_mem
    change m+1 < C.d (i+2)
    have := L.many (i+2)
    omega
  obtain ⟨hr₀,ht₀,_,_⟩ := L.golden_data he i
  obtain ⟨hr₁,_,_,h₁⟩ := L.golden_data he (i+1)
  have hg := L.cross_gap hfour i hz hr₀ hr₁ ht₀
  have hu : L.u (i+1) ≤ q^m := by
    rw [u,div_le_iff₀ (L.rp _),t,show i+1+1=i+2 by omega,L.maximum,←he',pow_succ]
    linarith [mul_le_mul_of_nonneg_left h₁ (pow_pos L.pos m).le]
  have hp := L.pos
  have hlt : 1 ≤ L.t i * q^m * (2-q) := by
    have h₂ := mul_le_mul_of_nonneg_right hr (mul_pos (pow_pos hp m) (sub_pos.mpr L.grow)).le
    have h₃ := mul_le_mul_of_nonneg_left hu (L.tp i).le
    linarith
  have hq : (2-q)*q^2 = 1 := by linear_combination (1-q)*he
  have hh := mul_le_mul_of_nonneg_right hlt (pow_pos hp 2).le
  rw [one_mul,mul_assoc,hq,mul_one] at hh
  have hl := hh.trans (mul_le_of_le_one_left (pow_pos hp m).le ht)
  have hl' := (pow_le_pow_iff_right₀ L.grow).mp hl
  have hv := L.far_four i (by unfold m at *;omega)
  have h₂ := mul_lt_of_lt_one_left (pow_pos hp m) (hr.trans_lt hv)
  rw [show m=2 by omega] at h₂ hh
  exact h₂.not_ge hh

theorem golden_many (hfour : 4 ≤ C.s) (he : q^2 = q+1) (i : ℤ) : 2 < C.d i := by
  by_contra! h
  have hx : C.d i = 2 := by have := L.many i;omega
  obtain ⟨_,_,hl,hr⟩ := L.golden_data he (i-1)
  exact L.golden_obstruction hfour he (i-1)
    (by rwa [t,sub_add_cancel,L.maximum,hx,show (2:ℕ)-1=1 by decide,pow_one])
    (by rwa [t,sub_add_cancel,L.maximum,hx,show (2:ℕ)-1=1 by decide,pow_one])

theorem golden_equal (hfour : 4 ≤ C.s) (he : q^2 = q+1) (i : ℤ) : L.r i = 1 := by
  rcases lt_trichotomy 1 (L.r i) with hr|hr|hr
  · have h : C.d (i+2) = 2 := ((L.layer i).skew L.symm hr).2.2
    exact ((L.golden_many hfour he _).ne' h).elim
  · exact hr.symm
  have hr' : 1 < (C.triple L.size i).rev.r := (one_lt_inv₀ (L.rp _)).mpr hr
  have h : C.d i = 2 := ((L.layer i).rev.skew L.symm hr').2.2
  exact ((L.golden_many hfour he _).ne' h).elim

theorem golden_step (hfour : 4 ≤ C.s) (he : q^2 = q+1) (i : ℤ) :
    C.p (i+2) = -C.p i + q • C.p (i+1) := by
  have hd : C.d (i+1)=3 := by
    have h₂ := L.golden_many hfour he (i+1)
    have h₄ := L.width (i+1)
    by_contra! hn
    have h := L.far_four (i-1) (by rw [show i-1+2=i+1 by omega];omega)
    exact h.ne (L.golden_equal hfour he _)
  have hr := L.golden_equal hfour he i
  obtain ⟨j,hj,ha⟩ := (L.layer i).equal_param L.symm hr
  change L.a i*q^j = q-1 at ha
  have ht : L.t i = q := by
    rw [t,L.maximum,hd,show (3:ℕ)-1=2 by decide]
    interval_cases j
    · rw [pow_zero,mul_one] at ha
      rw [ha]
      linear_combination q*he
    rw [pow_one] at ha
    have hv : L.t i = 1 := by
      rw [t,L.maximum,hd,show (3:ℕ)-1=2 by decide,sq,←mul_assoc,ha]
      linarith
    exact (L.golden_obstruction hfour he i hv.le (hv.trans hr.symm).le).elim
  rw [L.recurrence,hr,ht,neg_smul,one_smul]

end IndexedSpokes.SmallRate

end Directions.Critical
