import Directions.Rotation.Kinetic27Conclusion

/-!
# A degree-thirty comparison for the rotation estimate

The degree-thirty minorant, tangent and tail parameters below give the bound
17464090661565 / 11484818243323 under the hypotheses of the rotating cut
argument in Paper I. The estimates concern measures and interval tests.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set

namespace Directions.Volterra
open MeasureTheory Set Slab Trace

/- For 2 ≤ j ≤ 30 the coefficient of a^j in barrier29 is
   1 / (2j(j-1)). Dividing each coefficient by 1 - 2^(1-j)
   undoes the dyadic difference and gives poly29. -/
def barrier29 (a : ℝ) :=
    a^2/4 + a^3/12 + a^4/24 +
    a^5/40 + a^6/60 + a^7/84 +
    a^8/112 + a^9/144 + a^10/180 +
    a^11/220 + a^12/264 + a^13/312 +
    a^14/364 + a^15/420 + a^16/480 +
    a^17/544 + a^18/612 + a^19/684 +
    a^20/760 + a^21/840 + a^22/924 +
    a^23/1012 + a^24/1104 + a^25/1200 +
    a^26/1300 + a^27/1404 + a^28/1512 +
    a^29/1624 + a^30/1740

def slopeBound29 (a : ℝ) :=
    a^1/2 + a^2/4 + a^3/6 +
    a^4/8 + a^5/10 + a^6/12 +
    a^7/14 + a^8/16 + a^9/18 +
    a^10/20 + a^11/22 + a^12/24 +
    a^13/26 + a^14/28 + a^15/30 +
    a^16/32 + a^17/34 + a^18/36 +
    a^19/38 + a^20/40 + a^21/42 +
    a^22/44 + a^23/46 + a^24/48 +
    a^25/50 + a^26/52 + a^27/54 +
    a^28/56 + a^29/58

def poly29 (a : ℝ) :=
    a^2/2 + a^3/9 + a^4/21 +
    2*a^5/75 + 8*a^6/465 + 16*a^7/1323 +
    8*a^8/889 + 16*a^9/2295 + 128*a^10/22995 +
    256*a^11/56265 + 256*a^12/67551 + 512*a^13/159705 +
    2048*a^14/745381 + 4096*a^15/1720215 + 1024*a^16/491505 +
    2048*a^17/1114095 + 32768*a^18/20053863 + 65536*a^19/44826453 +
    65536*a^20/49807265 + 131072*a^21/110100375 + 524288*a^22/484441881 +
    1048576*a^23/1061158659 + 524288*a^24/578813883 + 1048576*a^25/1258291125 +
    8388608*a^26/10905190075 + 16777216*a^27/23555210913 + 16777216*a^28/25367150403 +
    33554432*a^29/54492397365 + 134217728*a^30/233538846285

theorem barrier_zero29 : barrier29 0 = 0 := by norm_num [barrier29]

theorem barrier_identity29 (a : ℝ) : poly29 a = barrier29 a + 2 * poly29 (a/2) := by
  unfold poly29 barrier29
  ring

theorem barrier_slope29 {a : ℝ} (ha : 0 ≤ a) :
    (1-a) * slopeBound29 a + barrier29 a ≤ a / 2 := by
  unfold barrier29 slopeBound29
  linarith only [pow_nonneg ha 30]

theorem barrier_secant29 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    barrier29 a - barrier29 b ≤ (a-b) * slopeBound29 a := by
  unfold barrier29 slopeBound29
  have h1 := tangent ha hb 1
  have h2 := tangent ha hb 2
  have h3 := tangent ha hb 3
  have h4 := tangent ha hb 4
  have h5 := tangent ha hb 5
  have h6 := tangent ha hb 6
  have h7 := tangent ha hb 7
  have h8 := tangent ha hb 8
  have h9 := tangent ha hb 9
  have h10 := tangent ha hb 10
  have h11 := tangent ha hb 11
  have h12 := tangent ha hb 12
  have h13 := tangent ha hb 13
  have h14 := tangent ha hb 14
  have h15 := tangent ha hb 15
  have h16 := tangent ha hb 16
  have h17 := tangent ha hb 17
  have h18 := tangent ha hb 18
  have h19 := tangent ha hb 19
  have h20 := tangent ha hb 20
  have h21 := tangent ha hb 21
  have h22 := tangent ha hb 22
  have h23 := tangent ha hb 23
  have h24 := tangent ha hb 24
  have h25 := tangent ha hb 25
  have h26 := tangent ha hb 26
  have h27 := tangent ha hb 27
  have h28 := tangent ha hb 28
  have h29 := tangent ha hb 29
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29]

theorem poly_le_square29 {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) : poly29 a ≤ a^2 := by
  unfold poly29
  have h (n : ℕ) (hn : 2 ≤ n) := pow_le_pow_of_le_one ha hb hn
  linarith only [h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide), h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide), h 16 (by decide), h 17 (by decide), h 18 (by decide), h 19 (by decide), h 20 (by decide), h 21 (by decide), h 22 (by decide), h 23 (by decide), h 24 (by decide), h 25 (by decide), h 26 (by decide), h 27 (by decide), h 28 (by decide), h 29 (by decide), h 30 (by decide), sq_nonneg a]

/- Keep the quadratic term exactly. Bound each higher monomial by
   its tangent at x. The centre of the remaining square is
   x + b - P'(x), computed exactly as a rational number. -/
theorem poly_cap29 {a : ℝ} (ha : 0 ≤ a) :
    (833/1600:ℝ) * a - poly29 a ≤ 6021170825081/50000000000000 := by
  have hh : (0:ℝ) ≤ 108677419/250000000 := by norm_num
  have h2 := tangent hh ha 2
  have h3 := tangent hh ha 3
  have h4 := tangent hh ha 4
  have h5 := tangent hh ha 5
  have h6 := tangent hh ha 6
  have h7 := tangent hh ha 7
  have h8 := tangent hh ha 8
  have h9 := tangent hh ha 9
  have h10 := tangent hh ha 10
  have h11 := tangent hh ha 11
  have h12 := tangent hh ha 12
  have h13 := tangent hh ha 13
  have h14 := tangent hh ha 14
  have h15 := tangent hh ha 15
  have h16 := tangent hh ha 16
  have h17 := tangent hh ha 17
  have h18 := tangent hh ha 18
  have h19 := tangent hh ha 19
  have h20 := tangent hh ha 20
  have h21 := tangent hh ha 21
  have h22 := tangent hh ha 22
  have h23 := tangent hh ha 23
  have h24 := tangent hh ha 24
  have h25 := tangent hh ha 25
  have h26 := tangent hh ha 26
  have h27 := tangent hh ha 27
  have h28 := tangent hh ha 28
  have h29 := tangent hh ha 29
  norm_num at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
  unfold poly29
  linarith only [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
    sq_nonneg (a - (28317163704164422447509033656186572399232923829431734815375225142449517600728086546467656776330186839245968753766065931159595103771096091191310457581945408984453958119810602491336594139034656054700703290365807605440005596576730484840213949257237716245527954205121721170726166902046898046329739476496310588770347250373/65140403548549629210905397717189826119837557350410999434506593200544500353057760059837623071569864775451352834068075026152655482292175292968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))]

end Directions.Volterra


/- Adapted from Directions.Rotation.Volterra27Comparison. -/
namespace Directions.Volterra
open Slab Trace
variable {x X U : ℝ → ℝ} {A a b : ℝ}

theorem lower_step29 {d ε : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hab : b < a)
    (he : 0 < ε) (hstep : 5 * (a-b) ≤ ε)
    (hd : a / 2 ≤ (1-a)*d + U a)
    (hs : (a-b) * (d - 5*(a-b)) ≤ U a - U b)
    (hprev : barrier29 b ≤ U b + ε) :
    barrier29 a ≤ U a + ε := by
  by_contra! h
  have h₁ : slopeBound29 a + ε < d := by
    by_contra! h'
    linarith only [barrier_slope29 ha, h, hd, mul_nonneg ha he.le,
      mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr ha')]
  have h₂ : slopeBound29 a < d - 5*(a-b) := by linarith
  linarith only [hprev, h, barrier_secant29 ha hb, hs,
    mul_lt_mul_of_pos_left h₂ (sub_pos.mpr hab)]

theorem barrier_le29 (hA : A ≤ 1) (hz : U 0 = 0)
    (hd : ∀ a ∈ Icc 0 A, ∃ d : ℝ, a / 2 ≤ (1-a)*d + U a ∧
      ∀ b ∈ Icc 0 a, (a-b) * (d - 5*(a-b)) ≤ U a - U b)
    (ha : a ∈ Icc 0 A) : barrier29 a ≤ U a := by
  apply le_of_forall_pos_le_add
  intro ε he
  have h (n : ℕ) : ∀ c ∈ Icc (0:ℝ) A, c ≤ n * (ε / 5) → barrier29 c ≤ U c + ε := by
    induction n with
    | zero =>
      intro c hc hb
      rw [Nat.cast_zero, zero_mul] at hb
      rw [hb.antisymm hc.1, hz, barrier_zero29]
      exact le_add_of_nonneg_right he.le
    | succ n ih =>
      intro c hc hb
      rcases hc.1.eq_or_lt with hc' | hc'
      · rw [← hc', hz, barrier_zero29]
        exact le_add_of_nonneg_right he.le
      let b := max 0 (c - ε / 5)
      have b₀ : 0 ≤ b := le_max_left _ _
      have b₁ : b < c := max_lt hc' (sub_lt_self _ (by positivity))
      have bn : b ≤ n * (ε / 5) := by
        rw [Nat.cast_succ] at hb
        exact max_le (by positivity) (by linarith)
      obtain ⟨d, hd', hs⟩ := hd c hc
      have hstep : 5 * (c-b) ≤ ε := by
        linarith only [show c-ε/5 ≤ b from le_max_right _ _]
      exact lower_step29 hc.1 (hc.2.trans hA) b₀ b₁ he hstep hd'
        (hs b ⟨b₀, b₁.le⟩) (ih b ⟨b₀, b₁.le.trans hc.2⟩ bn)
  obtain ⟨n, hn⟩ := exists_nat_gt (a / (ε / 5))
  exact h n a ha ((div_lt_iff₀ (by positivity : 0 < ε / 5)).mp hn).le

theorem poly_le29 (hA : A ≤ 1) (hp : ∀ a ∈ Icc 0 A, 0 ≤ X a)
    (hd : ∀ a ∈ Icc 0 A, barrier29 a ≤ X a - 2*X (a/2))
    (ha : a ∈ Icc 0 A) : poly29 a ≤ X a := by
  have h (n : ℕ) : ∀ c ∈ Icc (0:ℝ) A, poly29 c ≤ X c + (1/2)^n*c^2 := by
    induction n with
    | zero =>
      intro c hc
      rw [pow_zero, one_mul]
      exact (poly_le_square29 hc.1 (hc.2.trans hA)).trans (le_add_of_nonneg_left (hp c hc))
    | succ n ih =>
      intro c hc
      have hhalf : c/2 ∈ Icc (0:ℝ) A := ⟨div_nonneg hc.1 (by norm_num), (half_le_self hc.1).trans hc.2⟩
      rw [pow_succ, barrier_identity29]
      linarith only [hd c hc, ih (c/2) hhalf]
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he (show (1/2:ℝ) < 1 by norm_num)
  have hc : a^2 ≤ 1 := by nlinarith only [ha.1, ha.2, hA]
  exact (h n a ha).trans (add_le_add_right
    ((mul_le_of_le_one_right (by positivity) hc).trans hn.le) _)

theorem moment_barrier29 (hA : A ≤ 1) (hz : X 0 = 0)
    (hp : ∀ a ∈ Icc 0 A, 0 ≤ X a)
    (hs : ∀ a ∈ Icc 0 A, ∀ b ∈ Icc 0 a,
      (a-b)*(x a - 5*(a-b)) ≤ X a - X b ∧ X a - X b ≤ (a-b)*x a)
    (hd : ∀ a ∈ Icc 0 A, a / 2 ≤ (1-a)*(x a - x (a/2)) + (X a - 2*X (a/2)))
    (ha : a ∈ Icc 0 A) : poly29 a ≤ X a := by
  apply poly_le29 hA hp _ ha
  intro c hc
  refine barrier_le29 (U := fun v => X v - 2 * X (v/2)) hA (by simp [hz]) ?_ hc
  intro v hv
  refine ⟨x v - x (v/2), hd v hv, ?_⟩
  intro w hw
  have hv' : v/2 ∈ Icc (0:ℝ) A := ⟨div_nonneg hv.1 (by norm_num), (half_le_self hv.1).trans hv.2⟩
  have hw' : w/2 ∈ Icc (0:ℝ) (v/2) :=
    ⟨div_nonneg hw.1 (by norm_num), div_le_div_of_nonneg_right hw.2 (by norm_num)⟩
  linarith only [(hs v hv w hw).1, (hs _ hv' _ hw').2]

end Directions.Volterra


/- Adapted from Directions.Rotation.Volterra27Moment. -/
namespace Directions.Volterra
open Slab Trace
variable {q : ℝ → ℝ} {m s a b : ℝ}

structure Window29 (q : ℝ → ℝ) : Prop where
  mono : Monotone q
  floor : 1 / 5 ≤ q (767/1600)
  cap : q 1 ≤ 1

theorem Window29.bounds (w : Window29 q) (hm : m ≤ 833/1600) :
    1/5 ≤ q (1-m) :=
  w.floor.trans (w.mono (by linarith))

theorem Window29.positive (w : Window29 q) (hm : m ≤ 833/1600) : 0 < q (1-m) :=
  lt_of_lt_of_le (by norm_num) (w.bounds hm)

theorem Window29.increment (w : Window29 q) (hm : m ≤ 833/1600) (hs : s ≤ m) :
    m-s ≤ 5 * (total q m - total q s) := by
  linarith only [(total_bounds w.mono hs).1,
    mul_le_mul_of_nonneg_left (w.bounds hm) (sub_nonneg.mpr hs)]

theorem Window29.growth (w : Window29 q) (hm : m ∈ Icc (0:ℝ) (833/1600)) :
    m/5 ≤ total q m ∧ total q m ≤ m := by
  have h := w.increment hm.2 hm.1
  have h' := (total_bounds w.mono hm.1).2
  rw [total_zero, sub_zero] at h h'
  rw [sub_zero] at h h'
  rw [sub_zero] at h'
  exact ⟨by linarith, (h'.trans (mul_le_of_le_one_right hm.1 w.cap))⟩

theorem Window29.strict (w : Window29 q) :
    StrictMonoOn (total q) (Icc (0:ℝ) (833/1600)) := by
  intro s _ m hm hsm
  linarith only [w.increment hm.2 hsm.le, hsm]

theorem Window29.moment_bounds (w : Window29 q) (hm : m ≤ 833/1600) (hs : s ≤ m) :
    s * (total q m - total q s) ≤ moment q m - moment q s ∧
    moment q m - moment q s ≤ m * (total q m - total q s) := by
  have h : 1-m ≤ 1-s := sub_le_sub_left hs _
  have hq (u : ℝ) (hu : u ∈ Icc (1-m) (1-s)) : 0 ≤ q u :=
    (w.positive hm).le.trans (w.mono hu.1)
  rw [total_sub w.mono, moment_sub w.mono,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_mono_on h (w.mono.intervalIntegrable.const_mul _)
      (moment_integrable w.mono _ _)
    intro u hu
    exact mul_le_mul_of_nonneg_right (by linarith only [hu.2]) (hq u hu)
  · apply intervalIntegral.integral_mono_on h (moment_integrable w.mono _ _)
      (w.mono.intervalIntegrable.const_mul _)
    intro u hu
    exact mul_le_mul_of_nonneg_right (by linarith only [hu.1]) (hq u hu)

theorem Window29.moment_pos (w : Window29 q) (hm : m ∈ Icc (0:ℝ) (833/1600)) :
    0 ≤ moment q m := by
  have h := (w.moment_bounds hm.2 hm.1).1
  rwa [zero_mul, moment_zero, sub_zero] at h

end Directions.Volterra


/- Adapted from Directions.Rotation.Volterra27Inverse. -/
namespace Directions.Volterra
open Slab Trace
variable {q : ℝ → ℝ} {m s a b : ℝ}

def Medians29 (q : ℝ → ℝ) : Prop :=
  ∀ m ∈ Icc (0:ℝ) (833/1600), ∀ s ∈ Icc (0:ℝ) m, total q s = total q m / 2 →
    total q m / 2 ≤ (1-total q m)*(m-s) + (moment q m - 2*moment q s)

theorem Window29.inverse (w : Window29 q) :
    ∃ x : ℝ → ℝ, ∀ a ∈ Icc 0 (total q (833/1600)),
      x a ∈ Icc (0:ℝ) (833/1600) ∧ total q (x a) = a := by
  have h (a : ℝ) : ∃ m : ℝ, a ∈ Icc 0 (total q (833/1600)) →
      m ∈ Icc (0:ℝ) (833/1600) ∧ total q m = a := by
    by_cases ha : a ∈ Icc 0 (total q (833/1600))
    · have h₀ : a ∈ Icc (total q 0) (total q (833/1600)) := by rwa [total_zero]
      obtain ⟨m, hm, he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 833/1600)
        (total_continuous w.mono).continuousOn h₀
      exact ⟨m, fun _ => ⟨hm, he⟩⟩
    exact ⟨0, fun h' => (ha h').elim⟩
  exact ⟨fun a => (h a).choose, fun a => (h a).choose_spec⟩

theorem Window29.secant (w : Window29 q) (hm : m ∈ Icc (0:ℝ) (833/1600))
    (hs : s ∈ Icc (0:ℝ) (833/1600)) (h : total q s ≤ total q m) :
    (total q m-total q s)*(m-5*(total q m-total q s)) ≤ moment q m - moment q s ∧
    moment q m - moment q s ≤ (total q m-total q s)*m := by
  have hsm := (w.strict.le_iff_le hs hm).mp h
  obtain ⟨hl, hu⟩ := w.moment_bounds hm.2 hsm
  have hs' : m-5*(total q m-total q s) ≤ s := by linarith only [w.increment hm.2 hsm]
  rw [mul_comm s] at hl
  rw [mul_comm m] at hu
  exact ⟨(mul_le_mul_of_nonneg_left hs' (sub_nonneg.mpr h)).trans hl, hu⟩

theorem Window29.poly_moment (w : Window29 q) (h : Medians29 q) :
    poly29 (total q (833/1600)) ≤ moment q (833/1600) := by
  let A := total q (833/1600)
  have hL : (833/1600:ℝ) ∈ Icc (0:ℝ) (833/1600) := ⟨by norm_num, le_rfl⟩
  have hA : A ∈ Icc 0 A := ⟨by linarith only [(w.growth hL).1],le_rfl⟩
  have h₀ : (0:ℝ) ∈ Icc 0 A := ⟨le_rfl,hA.1⟩
  obtain ⟨x,hx⟩ := w.inverse
  have hx₀ : x 0 = 0 := w.strict.injOn (hx 0 h₀).1 ⟨le_rfl,hL.1⟩
    ((hx _ h₀).2.trans (total_zero q).symm)
  have hxL : x A = 833/1600 := w.strict.injOn (hx A hA).1 hL (hx _ hA).2
  let X (a : ℝ) := moment q (x a)
  have h' : poly29 A ≤ X A := by
    refine moment_barrier29 (x := x) (X := X) ((w.growth hL).2.trans (by norm_num))
      (by rw [show X 0 = moment q (x 0) by rfl, hx₀, moment_zero])
      (fun _ ha => w.moment_pos (hx _ ha).1) ?_ ?_ hA
    · intro a ha b hb
      have hb' : b ∈ Icc 0 A := ⟨hb.1, hb.2.trans ha.2⟩
      have hu := w.secant (hx a ha).1 (hx b hb').1 (by rw [(hx _ hb').2, (hx _ ha).2]; exact hb.2)
      rw [(hx _ hb').2, (hx _ ha).2] at hu
      exact hu
    · intro a ha
      have hh : a/2 ∈ Icc 0 A :=
        ⟨div_nonneg ha.1 (by norm_num), (half_le_self ha.1).trans ha.2⟩
      have hs : x (a/2) ≤ x a :=
        (w.strict.le_iff_le (hx _ hh).1 (hx _ ha).1).mp
          (by rw [(hx _ hh).2, (hx _ ha).2]; exact half_le_self ha.1)
      have hh' := h _ (hx _ ha).1 _ ⟨(hx _ hh).1.1, hs⟩ (by rw [(hx _ hh).2, (hx _ ha).2])
      rw [(hx _ ha).2] at hh'
      exact hh'
  rwa [show X A = moment q (x A) by rfl, hxL] at h'

theorem Window29.weight_bound (w : Window29 q) (h : Medians29 q) :
    (∫ u in (767/1600:ℝ)..1, (u-767/1600)*q u) ≤ 6021170825081/50000000000000 := by
  have hL : (833/1600:ℝ) ∈ Icc (0:ℝ) (833/1600) := ⟨by norm_num, le_rfl⟩
  have ht := poly_cap29 (show 0 ≤ total q (833/1600) by linarith only [(w.growth hL).1])
  have he : (∫ u in (767/1600:ℝ)..1, (u-767/1600)*q u) =
      (833/1600)*total q (833/1600) - moment q (833/1600) := by
    unfold total moment
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (w.mono.intervalIntegrable.const_mul _) (moment_integrable w.mono _ _),
      show (1-833/1600:ℝ) = 767/1600 by norm_num]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  linarith only [he, ht, w.poly_moment h]

end Directions.Volterra


/- Adapted from Directions.Rotation.Volterra27Whole. -/
namespace Directions.Volterra
open Slab Trace intervalIntegral
variable {q : ℝ → ℝ} {a b D : ℝ}

def signedWeight29 (q : ℝ → ℝ) (u : ℝ) :=
  |u-3389693132313/10000000000000| * q u - (767/1600-3389693132313/10000000000000)*q u

theorem signed_integrable29 (hq : Monotone q) (a b : ℝ) :
    IntervalIntegrable (signedWeight29 q) volume a b :=
  (hq.intervalIntegrable.continuousOn_mul
    (g := fun u => |u-3389693132313/10000000000000|) (by fun_prop)).sub (hq.intervalIntegrable.const_mul _)

theorem signed_left29 (hq : Monotone q) :
    (∫ u in (0:ℝ)..(3389693132313/10000000000000), signedWeight29 q u) ≤
      (((3389693132313/10000000000000-992818132313/5000000000000)^2/2 - (0-992818132313/5000000000000)^2/2)) * -q (992818132313/5000000000000) := by
  rw [← integrate_linear]
  apply integral_mono_on (by norm_num) (signed_integrable29 hq _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro u hu
  unfold signedWeight29
  rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]
  rcases le_total u (992818132313/5000000000000) with h | h
  · linarith only [mul_le_mul_of_nonpos_left (hq h) (sub_nonpos.mpr h)]
  · linarith only [mul_le_mul_of_nonneg_left (hq h) (sub_nonneg.mpr h)]

theorem signed_middle29 (hq : Monotone q) :
    (∫ u in (3389693132313/10000000000000:ℝ)..(767/1600), signedWeight29 q u) ≤
      ((767/1600-767/1600)^2/2 - (3389693132313/10000000000000-767/1600)^2/2) * q (992818132313/5000000000000) := by
  rw [← integrate_linear]
  apply integral_mono_on (by norm_num) (signed_integrable29 hq _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro u hu
  unfold signedWeight29
  rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
  linarith only [mul_le_mul_of_nonpos_left (hq (show 992818132313/5000000000000 ≤ u by linarith only [hu.1]))
    (sub_nonpos.mpr hu.2)]

theorem signed_total29 (w : Window29 q) (hz : 0 ≤ q 0) (h : Medians29 q) :
    (∫ u in (0:ℝ)..1, signedWeight29 q u) ≤ 6021170825081/50000000000000 := by
  have hr : (∫ u in (767/1600:ℝ)..1, signedWeight29 q u) ≤ 6021170825081/50000000000000 := by
    apply le_trans _ (w.weight_bound h)
    apply le_of_eq
    apply integral_congr
    rw [uIcc_of_le (by norm_num : (767/1600:ℝ) ≤ 1)]
    intro u hu
    unfold signedWeight29
    rw [abs_of_nonneg (by linarith only [hu.1] : 0 ≤ u - 3389693132313/10000000000000)]
    ring
  have hq : 0 ≤ q (992818132313/5000000000000) := hz.trans (w.mono (by norm_num))
  rw [← integral_add_adjacent_intervals (signed_integrable29 w.mono 0 (767/1600))
    (signed_integrable29 w.mono _ _), ← integral_add_adjacent_intervals
    (signed_integrable29 w.mono 0 (3389693132313/10000000000000)) (signed_integrable29 w.mono _ _)]
  linarith only [signed_left29 w.mono, signed_middle29 w.mono, hr, hq]

theorem whole_bound29 (w : Window29 q) (hz : 0 ≤ q 0) (h : Medians29 q)
    (hd : (∫ u in (0:ℝ)..1, q u) = D)
    (hc : D / 2 + (D-1)*(3389693132313/10000000000000) ≤ ∫ u in (0:ℝ)..1, |u-3389693132313/10000000000000| * q u) :
    D ≤ 11484818243323/17464090661565 := by
  have hs := signed_total29 w hz h
  unfold signedWeight29 at hs
  rw [integral_sub (w.mono.intervalIntegrable.continuousOn_mul
    (g := fun u => |u-3389693132313/10000000000000|) (by fun_prop)) (w.mono.intervalIntegrable.const_mul _),
    intervalIntegral.integral_const_mul, hd] at hs
  linarith only [hs, hc]

theorem window_of_mean29 (hq : Monotone q) (he : q 1 ≤ 1)
    (hd : 5/8 ≤ ∫ u in (0:ℝ)..1, q u) : Window29 q := by
  have h₁ := integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 767/1600)
    hq.intervalIntegrable (intervalIntegrable_const (c := q (767/1600))) (fun _ hu => hq hu.2)
  have h₂ := integral_mono_on (μ := volume) (by norm_num : (767/1600:ℝ) ≤ 1)
    hq.intervalIntegrable (intervalIntegrable_const (c := (1:ℝ))) (fun _ hu => (hq hu.2).trans he)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁ h₂
  rw [← integral_add_adjacent_intervals
    (hq.intervalIntegrable : IntervalIntegrable q volume 0 (767/1600)) hq.intervalIntegrable] at hd
  exact ⟨hq, by linarith only [hd,h₁,h₂], he⟩

end Directions.Volterra


/- Adapted from Directions.Rotation.Volterra27Test. -/
namespace Directions.Volterra
open Slab Trace
variable {q : ℝ → ℝ} {m s t x : ℝ}

theorem Window29.supporting (w : Window29 q) (hm : m ≤ 833/1600) (hs : s ≤ m) (hx : x ≤ m) :
    total q x - total q s ≤ (x-s) * q (1-s) ∧
    s*(total q x - total q s) ≤ moment q x - moment q s := by
  rcases le_total s x with h | h
  · exact ⟨(total_bounds w.mono h).2, (w.moment_bounds (hx.trans hm) h).1⟩
  exact ⟨by linarith only [(total_bounds w.mono h).1],
    by linarith only [(w.moment_bounds (hs.trans hm) h).2]⟩

theorem Window29.cost_min (w : Window29 q) (hm : m ≤ 833/1600) (hs : s ≤ m) (hx : x ≤ m)
    (hp : 0 ≤ 1+m-2*s-2*t)
    (he : (1+m-2*s-2*t) * q (1-s) = 1-total q m) :
    cost q m t s ≤ cost q m t x := by
  obtain ⟨h₁,h₂⟩ := w.supporting hm hs hx
  unfold cost
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hp,
    congrArg (fun u => (x-s)*u) he]

theorem Window29.median_geometry (w : Window29 q) (hm : m ∈ Icc (0:ℝ) (833/1600))
    (hs : s ∈ Icc (0:ℝ) m) (he : total q s = total q m/2) :
    2*s ≤ m ∧ 0 ≤ moment q m - 2*moment q s ∧
    total q m / 2 ≤ (m-s) * q (1-s) := by
  have h := (total_bounds w.mono hs.1).1
  rw [sub_zero,total_zero,sub_zero] at h
  have h' := (total_bounds w.mono hs.2).2
  have h₁ := (w.moment_bounds hm.2 hs.2).1
  have h₂ := (w.moment_bounds (hs.2.trans hm.2) hs.1).2
  rw [moment_zero,total_zero,sub_zero,sub_zero] at h₂
  refine ⟨?_, ?_, by linarith only [h', he]⟩
  · exact le_of_mul_le_mul_right (by linarith only [h,h',he]) (w.positive (hs.2.trans hm.2))
  · linarith only [h₁,h₂,congrArg (fun v => s*v) he]

theorem Window29.median_test (w : Window29 q) (hm : m ∈ Icc (0:ℝ) (833/1600))
    (hs : s ∈ Icc (0:ℝ) m) (he : total q s = total q m/2)
    (htest : ∀ t ∈ Ioo (0:ℝ) m, TailBound q m t) :
    total q m / 2 ≤ (1-total q m)*(m-s) + (moment q m - 2*moment q s) := by
  obtain ⟨hsm, hmoment, hmz⟩ := w.median_geometry hm hs he
  have hz := w.positive (hs.2.trans hm.2)
  have hq : q (1-s) ≤ 1 := (w.mono (by linarith only [hs.1])).trans w.cap
  have hu := (w.growth hm).2
  let t := (1 + m - 2*s - (1-total q m)/q (1-s))/2
  have heq : (1+m-2*s-2*t) * q (1-s) = 1-total q m := by
    dsimp [t]
    field_simp
    ring
  rcases le_or_gt t 0 with ht | ht
  · have hlow : q (1-s) ≤ 1-total q m := by
      linarith only [heq, mul_le_mul_of_nonneg_right
        (show 1 ≤ 1+m-2*s-2*t by linarith only [ht,hsm]) hz.le]
    linarith only [hmoment, hmz, mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hs.2)]
  have hpos : 0 < 1+m-2*s-2*t :=
    pos_of_mul_pos_left (heq.symm ▸ (show 0 < 1-total q m by linarith only [hu,hm.2])) hz.le
  have hts : t ≤ m-s := by
    linarith only [hu,heq,mul_le_of_le_one_right hpos.le hq]
  have hsp : 0 < s := by
    by_contra! h
    rw [h.antisymm hs.1, total_zero] at he
    linarith only [(w.growth hm).1,he,ht,hts,hs.1]
  obtain ⟨x,hx,hc⟩ := htest t ⟨ht,by linarith only [hts,hsp]⟩
  have hc' := (w.cost_min hm.2 hs.2 hx.2 hpos.le heq).trans hc
  unfold cost at hc'
  rw [he] at hc'
  linarith only [hc']

theorem Window29.medians (w : Window29 q)
    (h : ∀ m ∈ Icc (0:ℝ) (833/1600), ∀ t ∈ Ioo (0:ℝ) m, TailBound q m t) :
    Medians29 q :=
  fun _ hm _ hs he => w.median_test hm hs he (h _ hm)

end Directions.Volterra


/- Adapted from Directions.Rotation.Volterra27Normalized. -/
namespace Directions.Volterra
open Slab Trace
variable {f g : ℝ → ℝ} {D c : ℝ} {p n : Measure ℝ}

def QuantileTests29 (f g : ℝ → ℝ) : Prop :=
  ∀ m : ℝ, (m = 1 ∨ m ∈ Icc (0:ℝ) (833/1600)) → ∀ t ∈ Ioo (0:ℝ) m,
    PassAt 1 (slice f g) (posTail f m) (negTail g m) t

theorem Shape.normalized29 (h : Shape f g) (hc : QuantileTests29 f g) :
    (∫ u in (0:ℝ)..1, f u) ≤ 11484818243323/17464090661565 := by
  let D := ∫ u in (0:ℝ)..1, f u
  have hd : (∫ u in (0:ℝ)..1, average f g u) = D := by
    rw [average_integral h.mono h.mono',← h.equal]
    unfold D
    ring
  rcases le_or_gt D (5/8) with hsmall|hbig
  · exact hsmall.trans (by norm_num)
  have he : average f g 1 ≤ 1 := by unfold Slab.average; linarith only [h.cap,h.cap']
  have hz : 0 ≤ average f g 0 := div_nonneg h.order (by norm_num)
  have w := window_of_mean29 (average_mono h.mono h.mono') he (hd.ge.trans' hbig.le)
  have hw := h.whole_lower (t := 3389693132313/10000000000000) (by norm_num) (hc _ (.inl rfl) _ (by norm_num))
  rw [show total (average f g) 1 = D by unfold total; rw [sub_self, hd]] at hw
  refine whole_bound29 w hz (w.medians ?_) hd hw
  intro m hm t ht
  exact h.scalar_test ⟨hm.1,hm.2.trans (by norm_num)⟩ (hc m (.inr hm) t ht)

theorem split_bound29 [IsFiniteMeasure p] [IsFiniteMeasure n]
    [NullSingletonClass p] [NullSingletonClass n]
    (hp : ∀ᵐ x ∂p, c < x ∧ x ≤ 1) (hn : ∀ᵐ x ∂n, x < c ∧ -x ≤ 1)
    (hpm : mass p = 1 / 2) (hnm : mass n = 1 / 2)
    (hpf : 2*first p = D) (hnf : 2*first n = -D)
    (ht : SplitTests p n c) : D ≤ 11484818243323/17464090661565 := by
  obtain ⟨f,hf,hfi,hfe,hft⟩ := upper_quantile hpm hp
  obtain ⟨g,hg,hgi,hge,hgt⟩ := lower_quantile hnm hn
  have p₁ := law_first (portion_law hf.measurable _) zero_le_one
  have n₁ := law_first (portion_law (f := fun u => -g u) hg.measurable.neg _) zero_le_one
  change 2*first (upper f 0) = _ at p₁
  change 2*first (Slab.lower g 0) = _ at n₁
  rw [hfe,hpf] at p₁
  rw [hge,hnf,intervalIntegral.integral_neg] at n₁
  have h : Shape f g := ⟨hf,hg,by linarith only [(hfi 0).1,(hgi 0).1],
    (hfi 1).2,(hgi 1).2,by linarith only [p₁,n₁]⟩
  rw [p₁]
  apply h.normalized29
  intro m hm t ht'
  have hm' : m ∈ Icc (0:ℝ) 1 := by
    rcases hm with h'|h'
    · rw [h']; exact ⟨zero_le_one,le_rfl⟩
    exact ⟨h'.1,h'.2.trans (by norm_num)⟩
  have hr : 1-m ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hm'.2,sub_le_self _ hm'.1⟩
  have hu : t < mass (p.restrict (Ioi (f (1-m)))) + mass (n.restrict (Iio (-g (1-m)))) := by
    rw [hft _ hr,hgt _ hr,pos_mass hf hm'.1,neg_mass hg hm'.1]
    linarith only [ht'.2]
  have hc := ht _ _ (hfi (1-m)).1 (by linarith only [(hgi (1-m)).1]) t ht'.1 hu
  rw [hft _ hr,hgt _ hr,← hfe,← hge] at hc
  exact hc

end Directions.Volterra


/- Adapted from Directions.Rotation.Volterra27Median. -/
namespace Directions.Volterra
open Slab Trace
variable {γ : Measure ℝ} {L : ℝ}

theorem balanced_bound29 [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : 0 < radius γ)
    (hbal : mass (γ.restrict (Ioi 0)) = mass (γ.restrict (Iio 0)))
    (hL : 0 < L) (hv : ∀ᵐ x ∂γ, value γ x ≤ L) (ht : TailTests L γ) :
    (17464090661565/11484818243323) * radius γ ≤ L := by
  let p := γ.restrict (Ioi 0)
  let n := γ.restrict (Iio 0)
  let k : NNReal := ⟨(mass γ)⁻¹,inv_nonneg.mpr (mass_pos γ)⟩
  let a := mass γ / L
  let b := -first γ / L
  have hm := mass_pos_of_radius hd
  have hk' : (k : ℝ) = (mass γ)⁻¹ := rfl
  have hk : 0 < (k : ℝ) := inv_pos.mpr hm
  have ha : 0 < a := div_pos hm hL
  have hi := integrable_coordinate hd
  have hc : ∀ᵐ x ∂γ, |a*x+b| ≤ 1 := by
    filter_upwards [hv] with x hx
    rw [show a*x+b = (mass γ*x-first γ)/L by dsimp [a,b]; ring,abs_div,abs_of_pos hL]
    exact (div_le_one hL).mpr ((value_jensen hi x).trans hx)
  have he : n+p = γ := split_at_zero γ
  have hp : ∀ᵐ x ∂p, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hn : ∀ᵐ x ∂n, x < 0 := ae_restrict_mem measurableSet_Iio
  have hs : mass n + mass p = mass γ := (mass_add _ _).symm.trans (congrArg mass he)
  change mass p = mass n at hbal
  have hmp : mass p = mass γ/2 := by linarith only [hs,hbal]
  have hmn : mass n = mass γ/2 := hbal.symm.trans hmp
  obtain ⟨hsf,hdf⟩ := half_moments hi he hp hn
  have hpm : mass (push k a b p) = 1/2 := by
    rw [push_mass,hmp,hk']
    field_simp
  have hnm : mass (push k a b n) = 1/2 := by
    rw [push_mass,hmn,hk']
    field_simp
  have hpf : 2*first (push k a b p) = radius γ / L := by
    rw [push_first (hi.mono_measure Measure.restrict_le_self),hmp,hk']
    dsimp [a,b]
    field_simp
    linarith only [hsf,hdf]
  have hnf : 2*first (push k a b n) = -(radius γ / L) := by
    rw [push_first (hi.mono_measure Measure.restrict_le_self),hmn,hk']
    dsimp [a,b]
    field_simp
    linarith only [hsf,hdf]
  have hL' : k*a*L = 1 := by
    rw [hk']
    dsimp [a]
    field_simp
  have : NullSingletonClass (push k a b p) := push_null ha
  have : NullSingletonClass (push k a b n) := push_null ha
  have h := split_bound29 (push_pos (k := k) ha hp (ae_restrict_of_ae hc))
    (push_neg (k := k) ha hn (ae_restrict_of_ae hc)) hpm hnm hpf hnf
    (push_tails hk ha hL' ht)
  linarith only [(div_le_iff₀ hL).mp h]

theorem median_bound_exact29 [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : 0 < radius γ) (hm : MinAtZero γ)
    (hv : ∀ᵐ x ∂γ, value γ x ≤ L) (ht : TailTests L γ) :
    (17464090661565/11484818243323) * radius γ ≤ L :=
  balanced_bound29 hd (median_balance (measure_singleton _) hm) (budget_pos hd hm hv) hv ht

theorem interval_bound29 [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hd : 0 < radius γ) (hm : MinAtZero γ) (ht : IntervalTests L γ) :
    (17464090661565/11484818243323) * radius γ ≤ L :=
  median_bound_exact29 hd hm (cap_of_intervals hd ht) (tails_of_intervals hd ht)

end Directions.Volterra


/- Adapted from Directions.Rotation.Volterra27Velocity. -/
namespace Directions.Volterra
open Slab Trace
variable {γ : Measure ℝ} {L c : ℝ} {a : NNReal}

theorem at_minimum29 [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hi : Integrable (fun z : ℝ => z) γ) (hm : 0 < mass γ)
    (hc : ∀ x, value γ c ≤ value γ x) (ht : IntervalTests L γ) :
    (17464090661565/11484818243323) * value γ c ≤ L := by
  have : NullSingletonClass (translated c γ) := push_null one_pos
  have hd : 0 < radius (translated c γ) := by
    rw [translated_radius]
    exact distance_pos hm hi c
  have h := interval_bound29 hd (translated_minimum hi hc) (translated_tests ht c)
  rwa [translated_radius] at h

theorem at_multiple29 [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hi : Integrable (fun z : ℝ => z) γ) (hm : 0 < mass γ)
    (hc : ∀ x, value γ c ≤ value γ x) (ha : 1 ≤ (a:ℝ)) (ht : IntervalTests L (a • γ)) :
    (17464090661565/11484818243323) * value γ c ≤ L := by
  have : NullSingletonClass (a • γ) := atomless_smul a
  have hi' : Integrable (fun z : ℝ => z) (a • γ) := hi.smul_measure_nnreal
  have hm' : 0 < mass (a • γ) := by
    rw [mass,measureReal_nnreal_smul_apply]
    exact mul_pos (lt_of_lt_of_le one_pos ha) hm
  have he (x : ℝ) : value (a • γ) x = a * value γ x := by
    rw [value,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul]
    rfl
  have hc' (x : ℝ) : value (a • γ) c ≤ value (a • γ) x := by
    rw [he,he]
    exact mul_le_mul_of_nonneg_left (hc x) a.coe_nonneg
  have h := at_minimum29 hi' hm' hc' ht
  rw [he] at h
  exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (value_nonneg _ _) ha)
    (by norm_num : (0:ℝ) ≤ 17464090661565/11484818243323)).trans h

end Directions.Volterra


/- Adapted from Directions.Rotation.Volterra27Sampled. -/
namespace Directions.Volterra
open Slab Trace Filter
open scoped Topology
variable {γ : Measure ℝ} {R C L : ℝ} {S : Set (Measure ℝ)}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → Measure ℝ}

theorem average_velocity29 [IsProbabilityMeasure P] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hb : InBox γ R) (hm : 0 < mass γ) (hs : TestedBox S R C) (hw : WindowScreen S)
    (h : CutAverages P Z γ) (hr : OrdinaryRows P Z S L) :
    ∃ c : ℝ, (∀ x, value γ c ≤ value γ x) ∧ (17464090661565/11484818243323) * value γ c ≤ L := by
  obtain ⟨w,hp⟩ := anchor_any hb hm
  obtain ⟨a,ha,ht⟩ := selected_multiple hs hw (approximates_of_average h hr w hp) hp hm
  obtain ⟨c,hc⟩ := distance_minimum hm hb.coord
  exact ⟨c,hc,at_multiple29 hb.coord hm hc ha ht⟩

theorem sampled_velocity29 [IsProbabilityMeasure P] [∀ j ω, IsFiniteMeasure (Z j ω)]
    [IsFiniteMeasure γ] [NullSingletonClass γ]
    {ρ : Measure (ℝ × ℝ)} {Λ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure Λ]
    {s b M : ℝ} {r : ℕ → ℝ} {A : ℕ → Set ℝ}
    (hs : TestedBox S R C) (hw : PlaneScreen ρ Λ) (ho : OrdinaryFamily ρ Λ M S)
    (ha : Trace.Chord.Sampled P Z ρ s b r A) (hr : OrdinaryRows P Z S L)
    (he : Trace.Chord.Negligible Λ r A) (hv : ObservationBound ρ Λ)
    (hp : HorizontalBound ρ R) (ht : OrdinarySlice ρ s b γ) (hm : 0 < mass γ) :
    ∃ c : ℝ, (∀ x, value γ c ≤ value γ x) ∧ (17464090661565/11484818243323) * value γ c ≤ L :=
  average_velocity29 (ordinary_box ht hp) hm hs (screen_of_plane hw ho)
    (ha.cut_averages ht hp hv he) hr

end Directions.Volterra


/- Adapted from Directions.Rotation.Volterra27Atlas. -/
namespace Directions.Volterra
open Slab Trace Trace.CutKernel Trace.Chord
variable {ρ : Measure (ℝ × ℝ)} {γ Λ : Measure ℝ} {R s l : ℝ}

theorem GoodSlope.velocity29 [IsFiniteMeasure ρ] [IsFiniteMeasure Λ]
    [IsFiniteMeasure γ] [NullSingletonClass γ] (h : GoodSlope Λ s)
    (hr : 0 ≤ R) (hp : HorizontalBound ρ R) (hw : PlaneScreen ρ Λ)
    (hv : ObservationBound ρ Λ) (hc : CutInput ρ Λ univ R)
    (ht : OrdinarySlice ρ s 0 γ) (hm : 0 < mass γ) :
    ∃ c : ℝ, (∀ x, value γ c ≤ value γ x) ∧
      (17464090661565/11484818243323) * value γ c ≤ lineDensity Λ s := by
  obtain ⟨_,G,hg,hd,hz,hn⟩ := h
  have hc' : CutInput ρ Λ G R := hc.mono fun _ h _ => h (mem_univ _)
  have he := edge_law hr hp hv hg hd hz
  have ho := ordinary_field hr hp hc'
  obtain ⟨r,A,ha,hr',hgood⟩ := hn.choose
  have hsam := he.sampled (field_meas ρ R) hg ha.2.1 (s := s)
    (fun j z hz' => (hgood j z hz').1) hr'
  exact sampled_velocity29 (selected_box hp Λ _) hw (selected_ordinary ρ Λ _)
    hsam (ho.draws hr' hgood) ha hv hp ht hm

end Directions.Volterra


/- Adapted from Directions.Rotation.Kinetic27Moving. -/
namespace Directions.Kinetic
open Slab Trace Filter
open scoped Topology
variable {ρ : Measure Plane} {γ Λ η : Measure ℝ} {s a c R : ℝ} {b : ℝ → ℝ}
variable [IsFiniteMeasure ρ] [IsFiniteMeasure Λ]

theorem Setting.moving_velocity29 (h : Setting ρ Λ γ R) (hg : Volterra.GoodSlope Λ s)
    (hd : HasDerivAt b (deriv b s) s) (ha : RowDerivatives ρ b s)
    (hq : ∃ q : ℝ, q ≠ -deriv b s ∧ FastAt ρ b s q) :
    ∃ η : Measure ℝ, IsFiniteMeasure η ∧ OrdinarySlice ρ s (b s) η ∧
      ∃ c : ℝ, (17464090661565/11484818243323) * value η c ≤ lineDensity Λ s := by
  obtain ⟨q,hq,hf⟩ := hq
  have ht := hf.twins h.horiz h.nonneg hd hq
  have hw := ht.thin h.lowered_observe h.lowered_screen hg.1
  obtain ⟨η,ht',hn,hs⟩ := moving_slice hd ha h.horiz hw
  obtain ⟨c,_,hc⟩ := hg.velocity29 h.nonneg (lowered_bound h.horiz (b s)) (h.screen _)
    (h.observe _) (h.tests _) (lowered_slice hs) (ht.positive hs)
  exact ⟨η,ht',hs,c,hc⟩

end Directions.Kinetic


/- Adapted from Directions.Rotation.Kinetic27Short. -/
namespace Directions.Kinetic
open Slab Trace Filter
open scoped Topology
variable {ρ : Measure Plane} {γ Λ σ η : Measure ℝ} {s b c k a l R : ℝ}

theorem short_velocity29 [IsFiniteMeasure ρ] [IsFiniteMeasure η]
    (hd : DensityAt σ s l) (hl : 0 < l) (ha : 11484818243323/17464090661565 < a)
    (hs : OrdinarySlice ρ s b η) (hp : HorizontalBound ρ R)
    (hv : (17464090661565/11484818243323) * value η c ≤ l) : Short ρ σ a s b := by
  intro k hk ε he
  have h₁ : value η c < a*l := by linarith only [hv,mul_lt_mul_of_pos_right ha hl]
  filter_upwards [strict_tangent hd hl hk hs hp h₁] with h hh
  refine ⟨b-c*(k*h),?_,hh.le.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))⟩
  exact (level_diff _ _ _ _ _).trans ((turn_symm _ _ _ _ _).le.trans hh.le)

theorem Setting.short_ae29 [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] [IsFiniteMeasure σ]
    (h : Setting ρ Λ γ R) (ha : 11484818243323/17464090661565 < a)
    (ho : ObservationBound ρ σ) (hc : σ ≪ volume)
    (hl : ∀ᵐ s : ℝ, lineDensity σ s = lineDensity Λ s) {p : ℝ → ℝ}
    (hp : Controlled σ a (fun s => level ρ s (p s))) :
    ∀ᵐ s : ℝ, 0 < lineDensity σ s → Short ρ σ a s (p s) := by
  filter_upwards [hl,Volterra.good_slope_ae Λ,lineDensity_ae σ,dichotomy ho hc h.axes hp,
    ae_derivative_at_bounded_slope p,row_derivatives_ae ho hp hc] with s he hg hd hu hb hr
  intro hpos
  rcases hu hpos with hslow|hfast
  · exact short_slow hslow hp
  obtain ⟨q,hq,hf⟩ := hfast (-deriv p s)
  obtain ⟨η,hi,hs,c,hv⟩ := h.moving_velocity29 hg (hb (hf.local h.horiz h.nonneg)) hr ⟨q,hq,hf⟩
  rw [← he] at hv
  exact short_velocity29 hd hpos ha hs h.horiz hv

end Directions.Kinetic


/- Adapted from Directions.Rotation.Kinetic27Regular. -/
namespace Directions.Kinetic
open Slab Trace Filter
open scoped Topology
variable {ρ : Measure Plane} [IsProbabilityMeasure ρ] {Λ γ σ : Measure ℝ}
    [IsFiniteMeasure Λ] [IsFiniteMeasure σ] {s t x y a b R : ℝ}

theorem Setting.regular29 (h : Setting ρ Λ γ R) (ho : ObservationBound ρ σ)
    (hc : σ ≪ volume) (ha : 11484818243323/17464090661565 < a) (hb : a < b)
    (hl : ∀ᵐ s : ℝ, lineDensity σ s = lineDensity Λ s) :
    Regular (h.motion ho hc) a b := by
  intro f g hf hg A B hab hh
  have ha' : 0 < a := lt_trans (by norm_num) ha
  let p (s : ℝ) := rankLine ρ s (f s)
  have hp : Controlled σ a (fun s => level ρ s (p s)) := by
    rw [show (fun s => level ρ s (p s)) = f from funext fun s => h.rank s (hf.range s)]
    exact ⟨ha'.le,hf.speed⟩
  have hg' : Controlled σ 1 g := ⟨zero_le_one,hg⟩
  have hz : deriv g =ᵐ[volume.restrict (Ioo A B)] fun _ => 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae (hg'.deriv_ae hc),
      ae_restrict_of_ae (h.short_ae29 ha ho hc hl hp),ae_restrict_of_ae (lineDensity_ae σ)]
      with s hs hd ht he
    rcases lt_or_ge 0 (lineDensity σ s) with hpos|hpos
    · have hu := h.local_steps ho hc ha' hb (hf.range s) (ht hpos) he hpos
      have hc' : g =ᶠ[𝓝 s] (fun _ => g s) := hh s hs hu
      exact ((hasDerivAt_const s (g s)).congr_of_eventuallyEq hc').deriv
    exact abs_nonpos_iff.mp (by linarith only [hd,hpos])
  apply sub_eq_zero.mp
  rw [← hg'.integral_deriv hc hab.le,integral_Ioc_eq_integral_Ioo,integral_congr_ae hz,
    integral_zero]

end Directions.Kinetic


/- Adapted from Directions.Rotation.Kinetic27Conclusion. -/
namespace Directions.Kinetic
open Slab Trace Filter
open scoped Topology
variable {ρ : Measure Plane} [IsProbabilityMeasure ρ] {Λ γ σ : Measure ℝ}
    [IsFiniteMeasure Λ] [IsFiniteMeasure σ] {s t x y a b R : ℝ}

theorem Setting.budget29 (h : Setting ρ Λ γ R) (ho : ObservationBound ρ σ) (hc : σ ≪ volume)
    (hl : ∀ᵐ s : ℝ, lineDensity σ s = lineDensity Λ s) (hb : 11484818243323/17464090661565 < b) :
    1 ≤ b*mass σ := by
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have hr := h.regular29 ho hc ha hab hl
  have hn : ∀ᶠ n : ℕ in atTop,
      1 ≤ b*σ.real (Ioc (-(n:ℝ)) n) + 2*(mass σ-σ.real (Ioc (-(n:ℝ)) n)) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h₀ : -(n:ℝ) < n := by
      have h' : 0 < (n:ℝ) := by exact_mod_cast hn
      linarith
    have ht := hr.budget (lt_trans (by norm_num) ha) (lt_trans (by norm_num) hb) h₀
      (h.endpoint_cost ho hc _ _)
    rw [measureReal_compl measurableSet_Ioc,lineCDF_Ioc h₀.le] at ht
    rw [lineCDF_Ioc h₀.le]
    exact ht
  have hm := expanding σ
  have ht := (hm.const_mul b).add ((hm.const_sub (mass σ)).const_mul 2)
  rw [sub_self,mul_zero,add_zero] at ht
  exact ge_of_tendsto ht hn

theorem Setting.sharp_ac29 (h : Setting ρ Λ γ R) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ σ ≪ volume ∧ ObservationBound ρ σ ∧
      17464090661565/11484818243323 ≤ mass σ ∧ mass σ ≤ mass Λ := by
  obtain ⟨σ,hσ,hc,ho,hl,hm⟩ := h.clock
  refine ⟨σ,hσ,hc,ho,?_,hm⟩
  have ht : Tendsto (fun b : ℝ => b*mass σ) (𝓝[>] (11484818243323/17464090661565:ℝ))
      (𝓝 (11484818243323/17464090661565*mass σ)) :=
    (continuous_id'.mul continuous_const).continuousWithinAt
  have hg := ge_of_tendsto ht (show ∀ᶠ b : ℝ in 𝓝[>] (11484818243323/17464090661565:ℝ), 1 ≤ b*mass σ from
    eventually_mem_nhdsWithin.mono fun _ hb => h.budget29 ho hc hl hb)
  linarith only [hg]

theorem Setting.lower_bound29 (h : Setting ρ Λ γ R) :
    17464090661565/11484818243323 ≤ mass Λ := by
  obtain ⟨_,_,_,_,h₁,h₂⟩ := h.sharp_ac29
  exact h₁.trans h₂

end Directions.Kinetic

#print axioms Directions.Volterra.poly_cap29
#print axioms Directions.Volterra.interval_bound29
#print axioms Directions.Kinetic.Setting.sharp_ac29
#print axioms Directions.Kinetic.Setting.lower_bound29
