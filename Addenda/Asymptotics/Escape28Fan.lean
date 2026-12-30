module

public import Addenda.Asymptotics.Escape28Axes

/-!
# Thin angular windows in two linear coordinates

A window wider than a right angle can be replaced for the internal-edge
estimate by a right-angle subwindow. In both cases a single rectangle in
intercept coordinates contains all relevant points of the first set.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Real
open scoped ENNReal

namespace Directions.BandGap.Escape28.Radial

open Slab Trace

variable {a l r s w : ℝ} {p q : Plane}

def side (s : ℝ) := √(1+s^2)

theorem side_pos (s : ℝ) : 0 < side s := by unfold side; positivity

theorem side_sq (s : ℝ) : (side s)^2 = 1+s^2 := sq_sqrt (by positivity)

theorem span_le (hl : l < r) :
    budget/π*((r-l)/(side l*side r)) ≤ angles.real (Ioc l r) := by
  rw [lineCDF_Ioc hl.le,angle_cdf,angle_cdf,← mul_sub,add_sub_add_right_eq_sub]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg budget_pos.le pi_pos.le)
  have hh := Real.sin_le (sub_nonneg.mpr (arctan_mono hl.le))
  rw [sin_sub,sin_arctan,sin_arctan,cos_arctan,cos_arctan] at hh
  exact le_trans (le_of_eq (by
    unfold side
    field_simp)) hh

def crosses (l r : ℝ) (p q : Plane) :=
  (intercept l p-intercept l q)*(intercept r p-intercept r q) ≤ 0

theorem strip_iff (hw : 0 < w) :
    (p,q) ∈ stripDirections s w ↔ crosses (s-w) (s+w) p q := by
  change |intercept s p-intercept s q| ≤ w*|p.1-q.1| ↔ _
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,sq_abs]
  unfold crosses intercept
  constructor <;> intro hi <;> linarith only [hi]

theorem crosses_mono {l' r' : ℝ} (hl : l' ≤ l) (hr : r ≤ r')
    (hs : l < r) (hc : crosses l r p q) : crosses l' r' p q := by
  let x := p.1-q.1
  let y := p.2-q.2
  have he (v) : intercept v p-intercept v q = y-v*x := by unfold intercept x y; ring
  unfold crosses at hc ⊢
  simp_rw [he] at hc ⊢
  rcases le_total 0 x with hx|hx
  · have h₀ := mul_le_mul_of_nonneg_right hl hx
    have h₁ := mul_le_mul_of_nonneg_right hr hx
    have h₂ := mul_le_mul_of_nonneg_right hs.le hx
    rcases mul_nonpos_iff.mp hc with h|h
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [h.1]) (by linarith [h.2])
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [h.2]) (by linarith [h.1])
  have h₀ := mul_le_mul_of_nonpos_right hl hx
  have h₁ := mul_le_mul_of_nonpos_right hr hx
  have h₂ := mul_le_mul_of_nonpos_right hs.le hx
  rcases mul_nonpos_iff.mp hc with h|h
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [h.2]) (by linarith [h.1])
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [h.1]) (by linarith [h.2])

theorem window (hw : 0 < w) (s : ℝ) :
    ∃ l r, s-w ≤ l ∧ r ≤ s+w ∧ l < r ∧ 0 ≤ 1+l*r ∧
      ∀ p q, (p,q) ∈ stripDirections s w →
        (1+l*r)*((intercept l p-intercept l q)*(intercept r p-intercept r q)) ≤ 0 := by
  by_cases hh : 0 ≤ 1+(s-w)*(s+w)
  · exact ⟨s-w,s+w,le_rfl,le_rfl,by linarith,hh,
      fun _ _ h => mul_nonpos_of_nonneg_of_nonpos hh ((strip_iff hw).mp h)⟩
  have hn : s-w < 0 := by
    by_contra! he
    exact hh (by have := mul_nonneg he (show 0 ≤ s+w by linarith); linarith)
  have hp : 0 < s+w := by
    by_contra! he
    exact hh (by have := mul_nonneg_of_nonpos_of_nonpos hn.le he; linarith)
  let r := -1/(s-w)
  have he : 1+(s-w)*r = 0 := by unfold r; rw [mul_div_cancel₀ _ hn.ne]; ring
  refine ⟨s-w,r,le_rfl,?_,hn.trans (div_pos_of_neg_of_neg (by norm_num) hn),he.ge,?_⟩
  · exact le_of_mul_le_mul_left (a := w-s) (by linarith) (by linarith)
  intro p q _
  rw [he,zero_mul]

def extent (l r : ℝ) := 3*(r-l)/side r

theorem extent_pos (h : l < r) : 0 < extent l r :=
  div_pos (by linarith) (side_pos r)

theorem span_box (hp : p ∈ disk a) (hq : q ∈ disk a) (hl : l < r)
    (hc : (1+l*r)*((intercept l p-intercept l q)*(intercept r p-intercept r q)) ≤ 0) :
    |intercept l p-intercept l q| < 3*(r-l)/side r ∧
    |intercept r p-intercept r q| < 3*(r-l)/side l := by
  have hx : (p.1-q.1)^2+(p.2-q.2)^2 ≤ 4 := by
    change p.1^2+(p.2+a)^2 ≤ 1 at hp
    change q.1^2+(q.2+a)^2 ≤ 1 at hq
    linarith only [hp,hq,sq_nonneg (p.1+q.1),sq_nonneg (p.2+q.2+2*a)]
  have hy : (side r*(intercept l p-intercept l q))^2+
      (side l*(intercept r p-intercept r q))^2 ≤ 4*(r-l)^2 := by
    rw [mul_pow,mul_pow,side_sq,side_sq]
    unfold intercept at hc ⊢
    linarith only [hc,mul_le_mul_of_nonneg_left hx (sq_nonneg (r-l))]
  have h₀ := side_pos r
  have h₁ := side_pos l
  rw [lt_div_iff₀ (side_pos r),lt_div_iff₀ (side_pos l),
    ← sq_lt_sq₀ (by positivity : 0 ≤ |intercept l p-intercept l q| * side r) (by linarith),
    ← sq_lt_sq₀ (by positivity : 0 ≤ |intercept r p-intercept r q| * side l) (by linarith),
    mul_comm _ (side r),mul_comm _ (side l),mul_pow (side r),mul_pow (side l),sq_abs,sq_abs]
  rw [mul_pow (side r),mul_pow (side l)] at hy
  constructor
  · linarith only [hy,mul_nonneg (sq_nonneg (side l)) (sq_nonneg (intercept r p-intercept r q)),
      sq_pos_of_pos (sub_pos.mpr hl)]
  · linarith only [hy,mul_nonneg (sq_nonneg (side r)) (sq_nonneg (intercept l p-intercept l q)),
      sq_pos_of_pos (sub_pos.mpr hl)]

end Directions.BandGap.Escape28.Radial
