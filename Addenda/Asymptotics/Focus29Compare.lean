module

public import Addenda.Asymptotics.Focus29Star

/-!
# Comparing the scales seen by two marked directions

Once their ranks are separated, the density estimate at one center and
the upper bound at the other compare the two units. This gives a lower
bound on the triangle area in the scale of the selected observer.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Burst

variable {P : Finset ℂ} {E F : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {x y z : ℂ}
    {μ d : ℝ} {s : (ℂ × ℂ) → ℝ} {v : ℕ → ℝ} {B C D H A L R T k q n M K i j b : ℕ}
variable {a : ℂ × ℂ}

theorem apart_lt (h : Apart P R a e) : (R:ℝ) < |shift P (angle a) e| := by
  by_contra! hh
  have ht : label P e ≤ label P a+R ∧ label P a ≤ label P e+R :=
    bounds_iff.mp hh
  unfold Apart at h
  omega

theorem offset (ha : Located P B A C M s a) (he : Long P B e)
    (h : Apart P (4*A) a e) : 1 < |s a*(angle e-angle a)| := by
  by_contra! hu
  have ht := ha.2.2.1 1 (by omega) _ he.direction (by simpa using hu)
  unfold Apart label at h
  change rank (slopeSet P) (angle a) + 4*A < rank (slopeSet P) (angle e) ∨
    rank (slopeSet P) (angle e) + 4*A < rank (slopeSet P) (angle a) at h
  omega

theorem low (ha : Located P B A C M s a) (he : Long P B e) (hA : 0 < A)
    (h : Apart P (4*A) a e) (hm : |shift P (angle a) e| ≤ M) :
    |shift P (angle a) e|+1 ≤ 3*(A:ℝ)*|s a*(angle e-angle a)| := by
  let t := |s a*(angle e-angle a)|
  have h₁ : 1 < t := offset ha he h
  have ha' : 1 ≤ (A:ℝ) := Nat.one_le_cast.mpr hA
  by_cases hh' : t ≤ (↑(M+1):ℝ)
  · have ht := ha.2.2.1 ⌈t⌉₊ (Nat.ceil_le.mpr hh') _ he.direction (Nat.le_ceil t)
    have hh : |shift P (angle a) e| ≤ ↑(A*(⌈t⌉₊+1)) := bounds_iff.mpr ht
    have hv := Nat.ceil_lt_add_one (show 0 ≤ t from abs_nonneg _)
    push_cast at hh
    have hr := apart_lt h
    push_cast at hr
    change |shift P (angle a) e|+1 ≤ 3*(A:ℝ)*t
    linarith only [hh,hr,mul_le_mul_of_nonneg_left hv.le (Nat.cast_nonneg (α:=ℝ) A),ha']
  push_cast at hh'
  change |shift P (angle a) e|+1 ≤ 3*(A:ℝ)*t
  linarith only [lt_of_not_ge hh',hm,le_mul_of_one_le_left (show 0 ≤ t from abs_nonneg _) ha',h₁]

theorem high (ha : Located P B A C M s a) (he : Long P B e)
    (h : |shift P (angle a) e| ≤ M) :
    |s a*(angle e-angle a)| ≤ (C:ℝ)*(|shift P (angle a) e|+1) := by
  let t := |shift P (angle a) e|
  have h₁ := (bounds_iff (i:=label P e) (j:=label P a) (L:=⌈t⌉₊)).mp (Nat.le_ceil t)
  have hh := ha.2.2.2 ⌈t⌉₊ (Nat.ceil_le.mpr h) _ he.direction h₁.1 h₁.2
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Nat.ceil_lt_add_one (show 0 ≤ t from abs_nonneg _)).le (Nat.cast_nonneg _))

theorem scale_bound (ha : Located P B A C M s a) (he : Located P B A C M s e)
    (hA : 0 < A) (hC : 0 < C) (hf : a ≠ e → Apart P (4*A) a e)
    (h : |shift P (angle a) e| ≤ M) : s e ≤ 3*(A:ℝ)*C*s a := by
  by_cases hh : a = e
  · rw [hh]
    apply le_mul_of_one_le_left he.2.1.le
    exact_mod_cast (show 1 ≤ 3*A*C from show 0 < 3*A*C by positivity)
  have hlo := low ha he.1 hA (hf hh) h
  have h₀ := offset ha he.1 (hf hh)
  have ht : |shift P (angle e) a| = |shift P (angle a) e| :=
    abs_sub_comm (label P a:ℝ) (label P e)
  have hhi := high he ha.1 (ht.trans_le h)
  rw [ht,abs_mul,abs_of_pos he.2.1,abs_sub_comm (angle a)] at hhi
  rw [abs_mul,abs_of_pos ha.2.1] at hlo h₀
  have hp : 0 < |angle e-angle a| := by
    by_contra! hu
    have hzero := le_antisymm hu (abs_nonneg _)
    rw [hzero,mul_zero] at h₀
    linarith only [h₀]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hhi,mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℝ) C)]

def area (B A C : ℕ) := (4*τ B)^2 / (3*(A:ℝ)*C)

theorem det_bound (hb : 0 < B) (hA : 0 < A) (hC : 0 < C)
    (ha : Located P B A C M s a) (he : Located P B A C M s e) (hf : Long P B f)
    (hea : a ≠ e → Apart P (4*A) a e) (het : |shift P (angle a) e| ≤ M)
    (hef : Apart P (4*A) e f) :
    area B A C ≤ |span e*ordinate (s a) (angle a) f - span f*ordinate (s a) (angle a) e| := by
  have hs := scale_bound ha he hA hC hea het
  have heu := offset he hf hef
  rw [abs_mul,abs_of_pos he.2.1] at heu
  have hl : 1/(3*(A:ℝ)*C) ≤ |s a*(angle f-angle e)| := by
    rw [abs_mul,abs_of_pos ha.2.1,div_le_iff₀ (by positivity)]
    linarith only [heu,mul_le_mul_of_nonneg_right hs (abs_nonneg (angle f-angle e))]
  have ht : 0 < 4*τ B := mul_pos (by norm_num) (tau_pos hb)
  have h₁ : 4*τ B ≤ span e := he.1.span
  have h₂ : 4*τ B ≤ span f := hf.span
  rw [ordinate_eq hf,ordinate_eq he.1,
    show span e * (s a*(angle f-angle a)*span f) - span f*(s a*(angle e-angle a)*span e) =
      span e*span f*(s a*(angle f-angle e)) by ring,
    abs_mul,abs_of_pos (mul_pos (ht.trans_le h₁) (ht.trans_le h₂))]
  unfold area
  rw [pow_two,div_eq_mul_one_div]
  exact mul_le_mul (mul_le_mul h₁ h₂ ht.le (ht.le.trans h₁)) hl
    (by positivity) (mul_pos (ht.trans_le h₁) (ht.trans_le h₂)).le

def growth (B C H : ℕ) := 2*B+2*B*C*(H+1)+H

theorem growth_bound (hP : Bounded P B)
    (ha : Located P B A C M s a) (he : Long P B e)
    (ht : |shift P (angle a) e| ≤ M)
    (hi : |shift P (angle a) e| ≤ H*(i+1:ℝ)) :
    |span e| ≤ growth B C H ∧
      |ordinate (s a) (angle a) e| ≤ growth B C H*(i+1:ℝ) ∧
      |shift P (angle a) e| ≤ growth B C H*(i+1:ℝ) := by
  have h₁ := (span_bounds hP he).2
  have h₂ := high ha he ht
  have h₃ : |shift P (angle a) e|+1 ≤ (H+1:ℝ)*(i+1:ℝ) := by
    linarith only [hi,Nat.cast_nonneg (α:=ℝ) i]
  refine ⟨h₁.trans ?_,?_,hi.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  · exact_mod_cast (show 2*B ≤ growth B C H by unfold growth; omega)
  · rw [ordinate_eq he,abs_mul]
    apply (mul_le_mul (h₂.trans (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)))
      h₁ (abs_nonneg _) (by positivity)).trans
    have hw : 2*(B:ℝ)*C*(H+1:ℝ) ≤ growth B C H := by
      exact_mod_cast (show 2*B*C*(H+1) ≤ growth B C H by unfold growth; omega)
    linarith only [mul_le_mul_of_nonneg_right hw (show 0 ≤ (i:ℝ)+1 by positivity)]
  exact Nat.cast_le.mpr (show H ≤ growth B C H from Nat.le_add_left _ _)

end Directions.BandGap.Escape28.Clock.Focus
