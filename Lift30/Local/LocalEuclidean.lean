module

public import Lift30.Local.LocalPower

/-!
# Euclidean powers have exponent one on an infinite compact sample

At an accumulation point the unit directions of secants have a convergent
subsequence. Two nearby unit directions cannot occur at arbitrarily
different scales if the real exponent is strictly below one.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace Directions.BandGap.Lift

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {x : ι → ℝ} {y : ι → E} {c p r : ℝ}

def unitRay (X : E) : E := ‖X‖⁻¹ • X

theorem norm_unitRay {X : E} (hx : 0 < ‖X‖) : ‖unitRay X‖ = 1 := by
  rw [unitRay,norm_smul_of_nonneg (inv_pos.mpr hx).le,inv_mul_cancel₀ hx.ne']

theorem unitRay_closed (X : E) : unitRay X ∈ Metric.closedBall (0:E) 1 := by
  rcases (norm_nonneg X).eq_or_lt with h|h
  · simp [unitRay,norm_eq_zero.mp h.symm]
  simpa only [Metric.mem_closedBall,dist_zero_right] using (norm_unitRay h).le

theorem unitRay_estimate {X Y : E} (hx : 0 < ‖X‖) (hy : 0 < ‖Y‖)
    (hu : dist (unitRay X) (unitRay Y) ≤ 1) :
    ‖X-Y‖^2 ≤ ‖X‖^2+‖Y‖^2-‖X‖*‖Y‖ := by
  have he : 1 ≤ 2*⟪unitRay X,unitRay Y⟫ := by
    rw [dist_eq_norm] at hu
    have hh := pow_le_pow_left₀ (norm_nonneg _) hu 2
    rw [norm_sub_sq_real,norm_unitRay hx,norm_unitRay hy] at hh
    linarith
  have hxy : ⟪X,Y⟫ = ‖X‖*‖Y‖*⟪unitRay X,unitRay Y⟫ := by
    rw [unitRay,unitRay,real_inner_smul_left,real_inner_smul_right]
    field_simp
  rw [norm_sub_sq_real,hxy]
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hx.le hy.le)]

theorem ray_power_cut {X Y : E} (hc : 0 < c) (hr : 0 < r)
    (hx : ‖X‖ = c*r^p) (hy : ‖Y‖ = c)
    (hd : c*(1-r) ≤ ‖X-Y‖) (hr' : r < 1)
    (hu : dist (unitRay X) (unitRay Y) ≤ 1) :
    1 ≤ r^p + 2*r^(1-p) := by
  have hp := Real.rpow_pos_of_pos hr p
  have hh := unitRay_estimate (X := X) (Y := Y)
    (by rw [hx]; exact mul_pos hc hp) (by rwa [hy]) hu
  rw [hx,hy] at hh
  have hi := pow_le_pow_left₀ (mul_nonneg hc.le (sub_nonneg.mpr hr'.le)) hd 2
  have h₁ : r^p ≤ (r^p)^2+2*r := by
    apply le_of_mul_le_mul_left _ (show 0 < c^2 by positivity)
    linarith only [hh,hi,sq_nonneg (c*r)]
  have h₂ : r^p*r^(1-p) = r := by
    rw [← Real.rpow_add hr,add_sub_cancel,Real.rpow_one]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₁,h₂]

omit [InnerProductSpace ℝ E] in
theorem DistancePower.limit (h : DistancePower x y c p) (hp : 0 < p)
    {f : ℕ → ι} {u : ℝ} {v : E} (hi : Function.Injective (x ∘ f))
    (hx : Tendsto (x ∘ f) atTop (𝓝 u)) (hy : Tendsto (y ∘ f) atTop (𝓝 v)) (i : ℕ) :
    dist (y (f i)) v = c * dist (x (f i)) u ^ p := by
  have ht := (tendsto_const_nhds (x := y (f i))).dist hy
  have ht' := (tendsto_const_nhds (x := x (f i))).dist hx
  apply tendsto_nhds_unique ht
  apply ((tendsto_const_nhds (x := c)).mul (ht'.rpow_const (Or.inr hp.le))).congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  exact (h _ _ (hi.ne hn.ne)).symm

theorem shrinking_ray_pair [ProperSpace E]
    (a : ℕ → ℝ) (Z : ℕ → E) (ha : Tendsto a atTop (𝓝 0))
    (ha' : ∀ᶠ n in atTop, 0 < a n) (hp : 0 < p) (hp' : p < 1) :
    ∃ i j : ℕ, 0 < a i ∧ 0 < a j ∧ a i/a j < 1 ∧
      (a i/a j)^p + 2*(a i/a j)^(1-p) < 1 ∧
      dist (unitRay (Z i)) (unitRay (Z j)) ≤ 1 := by
  obtain ⟨z,_,g,hg,ht⟩ := (isCompact_closedBall (0:E) 1).tendsto_subseq
    (x := fun n => unitRay (Z n)) (fun n => unitRay_closed _)
  have hh := hg.tendsto_atTop.eventually ha'
  have he := Metric.tendsto_nhds.mp ht (1/3) (by norm_num)
  obtain ⟨k,hk,hz⟩ := (hh.and he).exists
  have hs : Tendsto (fun n => a (g n)/a (g k)) atTop (𝓝 0) := by
    simpa only [zero_div,Function.comp_apply] using (ha.comp hg.tendsto_atTop).div_const (a (g k))
  have hb : Tendsto (fun n => (a (g n)/a (g k))^p+2*(a (g n)/a (g k))^(1-p))
      atTop (𝓝 0) := by
    have h₁ := hs.rpow_const (Or.inr hp.le)
    have h₂ := hs.rpow_const (Or.inr (sub_pos.mpr hp').le)
    simpa only [Real.zero_rpow hp.ne',Real.zero_rpow (sub_pos.mpr hp').ne',mul_zero,add_zero]
      using h₁.add (h₂.const_mul 2)
  obtain ⟨n,hn,hw,hr,hb'⟩ := (hh.and (he.and ((hs.eventually_lt_const zero_lt_one).and
    (hb.eventually_lt_const zero_lt_one)))).exists
  refine ⟨g n,g k,hn,hk,hr,hb',?_⟩
  apply le_trans (dist_triangle _ z _)
  rw [dist_comm z]
  simp only [Function.comp_apply] at hz hw
  linarith

theorem DistancePower.exponent_one [ProperSpace E] (h : DistancePower x y c p)
    (hc : 0 < c) (ht : CompactTrack x y) : p = 1 := by
  obtain ⟨i,j,k,hij,hjk⟩ := ht.three
  have hp := h.positive hc ht
  have hp' := h.at_most_one hc hij hjk
  refine hp'.eq_or_lt.resolve_right ?_
  intro hp₁
  obtain ⟨f,hi,u,v,hx,hy⟩ := ht
  let a (n : ℕ) := dist (x (f n)) u
  let Z (n : ℕ) := y (f n)-v
  have hZ (n : ℕ) : ‖Z n‖ = c * a n ^ p := by
    rw [show ‖Z n‖ = dist (y (f n)) v from (dist_eq_norm ..).symm]
    exact h.limit hp hi hx hy n
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [a,Function.comp_apply,dist_self] using hx.dist (tendsto_const_nhds (x := u))
  have ha' : ∀ᶠ n in atTop, 0 < a n := by
    by_cases h₀ : ∃ m, x (f m) = u
    · obtain ⟨m,hm⟩ := h₀
      filter_upwards [eventually_gt_atTop m] with n hn
      exact dist_pos.mpr ((hi.ne hn.ne').trans_eq hm)
    push Not at h₀
    exact Eventually.of_forall fun n => dist_pos.mpr (h₀ n)
  obtain ⟨i,j,hai,haj,hr,hcut,hnear⟩ := shrinking_ray_pair a Z ha ha' hp hp₁
  have hr₀ := div_pos hai haj
  have hne : x (f i) ≠ x (f j) := by
    intro he
    have he' : a i = a j := congrArg (dist · u) he
    rw [he',div_self haj.ne'] at hr
    exact (lt_irrefl _ hr)
  have hpos := mul_pos hc (Real.rpow_pos_of_pos haj p)
  apply (not_le.mpr hcut)
  refine ray_power_cut (X := Z i) (Y := Z j) hpos hr₀ ?_ (hZ j) ?_ hr hnear
  · rw [hZ,Real.div_rpow hai.le haj.le,mul_assoc,mul_div_cancel₀ _
      (Real.rpow_pos_of_pos haj p).ne']
  have hdist : a j*(1-a i/a j) ≤ dist (x (f i)) (x (f j)) := by
    rw [mul_sub,mul_one,mul_div_cancel₀ _ haj.ne']
    have hh := dist_triangle (x (f j)) (x (f i)) u
    rw [dist_comm (x (f j)) (x (f i))] at hh
    unfold a
    linarith
  have hpow : 1-a i/a j ≤ (1-a i/a j)^p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (sub_pos.mpr hr) (sub_le_self _ hr₀.le) hp'
  rw [show Z i-Z j = y (f i)-y (f j) from sub_sub_sub_cancel_right ..,
    ← dist_eq_norm,h _ _ hne,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply le_trans (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg haj.le p))
  rw [← Real.mul_rpow haj.le (sub_pos.mpr hr).le]
  exact Real.rpow_le_rpow (mul_nonneg haj.le (sub_pos.mpr hr).le) hdist hp.le

theorem vector_cross {X Y : E} {u v : ℝ} (hx : ‖X‖^2 = c^2*u^2)
    (hy : ‖Y‖^2 = c^2*v^2) (he : ‖X-Y‖^2 = c^2*(u-v)^2) : v • X = u • Y := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real] at he
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,
    norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  linear_combination v*u*he + (v^2-v*u)*hx + (u^2-v*u)*hy

omit [InnerProductSpace ℝ E] in
theorem DistancePower.sq_one (h : DistancePower x y c 1)
    {i j : ι} (hi : x i ≠ x j) :
    ‖y i-y j‖^2 = c^2*(x i-x j)^2 := by
  rw [← dist_eq_norm,h _ _ hi,Real.rpow_one,mul_pow,Real.dist_eq,sq_abs]

theorem DistancePower.point_of_two (h : DistancePower x y c 1)
    {a b i : ι} {A B : E} (hab : x b ≠ x a) (ha : y a = x a • A + B)
    (hb : y b = x b • A + B) (ia : x i ≠ x a) (ib : x i ≠ x b) :
    y i = x i • A + B := by
  have hcross := vector_cross (h.sq_one ia) (h.sq_one hab) (by
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact h.sq_one ib)
  rw [ha,hb,add_sub_add_right_eq_sub,← sub_smul,smul_comm (x i-x a)] at hcross
  have hdiff := (smul_right_inj (sub_ne_zero.mpr hab)).mp hcross
  rw [sub_smul,sub_eq_iff_eq_add] at hdiff
  rwa [← add_assoc,sub_add_cancel] at hdiff

/-- Duplicate real velocities are allowed. The law is imposed only across
different velocities, and two anchors determine every point. -/
theorem DistancePower.affine_one (h : DistancePower x y c 1) (hc : 0 < c)
    {a b d : ι} (hab : x a < x b) (hbd : x b < x d) :
    ∃ A B : E, A ≠ 0 ∧ ∀ i, y i = x i • A + B := by
  let A := (x b-x a)⁻¹ • (y b-y a)
  let B := y a-x a • A
  have hd := h _ _ hab.ne'
  rw [Real.rpow_one] at hd
  have hA : A ≠ 0 := by
    have hn := dist_pos.mp (hd.symm ▸ mul_pos hc (dist_pos.mpr hab.ne') :
      0 < dist (y b) (y a))
    exact smul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hab.ne')) (sub_ne_zero.mpr hn)
  have ha : y a = x a • A + B := (add_sub_cancel ..).symm
  have hb : y b = x b • A + B := by
    have hh : y b-y a = (x b-x a) • A := (smul_inv_smul₀ (sub_ne_zero.mpr hab.ne') _).symm
    rw [sub_smul,sub_eq_iff_eq_add,sub_add_eq_add_sub,add_sub_assoc] at hh
    exact hh
  have hdd := h.point_of_two hab.ne' ha hb (hab.trans hbd).ne' hbd.ne'
  refine ⟨A,B,hA,fun i => ?_⟩
  by_cases hi : x i = x a
  · exact h.point_of_two hbd.ne' hb hdd (hi ▸ hab.ne) (hi ▸ (hab.trans hbd).ne)
  by_cases hj : x i = x b
  · exact h.point_of_two (hab.trans hbd).ne' ha hdd hi (hj ▸ hbd.ne)
  exact h.point_of_two hab.ne' ha hb hi hj

theorem DistancePower.affine [ProperSpace E] (h : DistancePower x y c p) (hc : 0 < c)
    (ht : CompactTrack x y) : p = 1 ∧ ∃ A B : E, A ≠ 0 ∧ ∀ i, y i = x i • A + B := by
  obtain ⟨a,b,d,hab,hbd⟩ := ht.three
  have hp := h.exponent_one hc ht
  subst p
  exact ⟨rfl,h.affine_one hc hab hbd⟩

end Directions.BandGap.Lift
