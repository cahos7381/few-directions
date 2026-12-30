module

public import Lift30.Local.LocalSupport

/-!
# A strip bound forces all translation periods to lie on one line

An archimedean argument with integer multiples suffices. The horizontal
projection of the group need not be dense or closed. The function being
translated need not have any regularity.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

variable {A : Type*} {f g : ℝ → ℝ → A} {a b x y : ℝ}

def ShiftPeriod (f : ℝ → ℝ → A) (a b : ℝ) : Prop :=
  ∀ x y : ℝ, f (x+a) (y+b) = f x y

def StripBound (f : ℝ → ℝ → A) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∀ x y : ℝ, |x| ≤ R → f x y = f 0 0 → |y| ≤ C

def Translate (f g : ℝ → ℝ → A) (a b : ℝ) : Prop :=
  ∀ x y : ℝ, f (x-a) (y-b) = g x y

theorem Translate.period (h : Translate f g a b) (h' : Translate f g x y) :
    ShiftPeriod f (a-x) (b-y) := by
  intro u v
  rw [← add_sub_assoc,← add_sub_assoc,h',← h,add_sub_cancel_right,add_sub_cancel_right]

theorem ShiftPeriod.zero (f : ℝ → ℝ → A) : ShiftPeriod f 0 0 := by
  intro u v
  rw [add_zero,add_zero]

theorem ShiftPeriod.add (h : ShiftPeriod f a b) (h' : ShiftPeriod f x y) :
    ShiftPeriod f (a+x) (b+y) := by
  intro u v
  rw [← add_assoc,← add_assoc,h',h]

theorem ShiftPeriod.neg (h : ShiftPeriod f a b) : ShiftPeriod f (-a) (-b) := by
  intro u v
  simpa only [neg_add_cancel_right] using (h (u+ -a) (v+ -b)).symm

theorem ShiftPeriod.sub (h : ShiftPeriod f a b) (h' : ShiftPeriod f x y) :
    ShiftPeriod f (a-x) (b-y) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem ShiftPeriod.nmul (h : ShiftPeriod f a b) (n : ℕ) :
    ShiftPeriod f (n*a) (n*b) := by
  induction n with
  | zero => simpa only [Nat.cast_zero,zero_mul] using ShiftPeriod.zero f
  | succ n hn => simpa only [Nat.cast_succ,add_mul,one_mul] using hn.add h

theorem ShiftPeriod.zmul (h : ShiftPeriod f a b) (m : ℤ) :
    ShiftPeriod f (m*a) (m*b) := by
  cases m with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,Int.cast_natCast] using h.nmul n
  | negSucc n => simpa only [Int.cast_negSucc,neg_mul] using (h.nmul (n+1)).neg

theorem StripBound.period {R : ℝ} (hf : StripBound f) (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ a b : ℝ, |a| ≤ R → ShiftPeriod f a b → |b| ≤ C := by
  obtain ⟨C,hC⟩ := hf R hR
  refine ⟨C,fun a b ha hp => hC a b ha ?_⟩
  simpa only [zero_add] using hp 0 0

theorem zero_of_bounded_nat_mul {C w : ℝ} (h : ∀ n : ℕ, |n*w| ≤ C) : w = 0 := by
  by_contra hw
  obtain ⟨n,hn⟩ := exists_nat_gt (C / |w|)
  have hh := h n
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at hh
  exact (not_lt.mpr hh) ((div_lt_iff₀ (abs_pos.mpr hw)).mp hn)

theorem StripBound.vertical (hf : StripBound f) (h : ShiftPeriod f 0 b) : b = 0 := by
  obtain ⟨C,hC⟩ := hf.period (le_refl 0)
  exact zero_of_bounded_nat_mul fun n => hC _ _ (by rw [mul_zero,abs_zero]) (h.nmul n)

theorem floor_remainder (u : ℝ) (ha : a ≠ 0) : |u - ⌊u/a⌋*a| ≤ |a| := by
  have he : u - ⌊u/a⌋*a = Int.fract (u/a)*a := by
    rw [Int.fract,sub_mul,div_mul_cancel₀ _ ha]
  rw [he,abs_mul,abs_of_nonneg (Int.fract_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le

theorem StripBound.det_zero (hf : StripBound f) (h : ShiftPeriod f a b)
    (h' : ShiftPeriod f x y) : a*y-b*x = 0 := by
  by_cases ha : a = 0
  · subst a
    rw [hf.vertical h,zero_mul,zero_mul,sub_zero]
  obtain ⟨C,hC⟩ := hf.period (abs_nonneg a)
  apply zero_of_bounded_nat_mul (C := |a| * C + |b| * |a|)
  intro n
  let m := ⌊(n:ℝ)*x/a⌋
  have hx : |n*x-m*a| ≤ |a| := floor_remainder (n*x) ha
  have hy := hC _ _ hx ((h'.nmul n).sub (h.zmul m))
  rw [show (n:ℝ)*(a*y-b*x) = a*(n*y-m*b)-b*(n*x-m*a) from by ring]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul b]
  exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg a))
    (mul_le_mul_of_nonneg_left hx (abs_nonneg b))

theorem StripBound.linear (hf : StripBound f) :
    ∃ p : ℝ, ∀ a b, ShiftPeriod f a b → b = p*a := by
  by_cases hn : ∃ a b, ShiftPeriod f a b ∧ a ≠ 0
  · obtain ⟨a,b,h,ha⟩ := hn
    refine ⟨b/a,fun x y h' => ?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff ha,mul_comm y]
    exact sub_eq_zero.mp (hf.det_zero h h')
  refine ⟨0,fun x y h => ?_⟩
  have hx : x = 0 := by_contra fun hx => hn ⟨x,y,h,hx⟩
  subst x
  rw [zero_mul]
  exact hf.vertical h

theorem StripBound.affine (hf : StripBound f) :
    ∃ p q : ℝ, ∀ a b, Translate f g a b → b = q+p*a := by
  by_cases ht : ∃ a b, Translate f g a b
  · obtain ⟨x,y,h⟩ := ht
    obtain ⟨p,hp⟩ := hf.linear
    refine ⟨p,y-p*x,fun a b h' => ?_⟩
    linarith only [hp _ _ (h'.period h)]
  exact ⟨0,0,fun a b h => (ht ⟨a,b,h⟩).elim⟩

theorem StripBound.power (hf : StripBound f) (g : ℝ → ℝ → A) :
    ∃ c p : ℝ, 0 < c ∧ ∀ u z : ℝ, 0 < u → 0 < z →
      Translate f g (Real.log u) (Real.log z) → z = c*u^p := by
  obtain ⟨p,q,hq⟩ := hf.affine (g := g)
  refine ⟨Real.exp q,p,Real.exp_pos q,fun u z hu hz h => ?_⟩
  have he := congrArg Real.exp (hq _ _ h)
  rwa [Real.exp_log hz,Real.exp_add,mul_comm p,← Real.rpow_def_of_pos hu] at he

theorem StripBound.pair_power {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {μ : Measure (ℝ × E)} (hf : StripBound f)
    (ht : ∀ᵐ z ∂(μ.prod μ), z.1.1 ≠ z.2.1 → z.1.2 ≠ z.2.2 ∧
      Translate f g (Real.log (dist z.1.1 z.2.1)) (Real.log (dist z.1.2 z.2.2))) :
    ∃ c p : ℝ, 0 < c ∧ PairPower μ c p := by
  obtain ⟨c,p,hc,hp⟩ := hf.power g
  refine ⟨c,p,hc,?_⟩
  unfold PairPower
  filter_upwards [ht] with z hz
  intro hne
  obtain ⟨hne',he⟩ := hz hne
  exact hp _ _ (dist_pos.mpr hne) (dist_pos.mpr hne') he

end Directions.BandGap.Lift
