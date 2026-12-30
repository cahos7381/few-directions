module

public import Lift30.Ranks.RankFlowRows
public import Lift30.Ranks.RankLayerLimit

/-! # Four crossings bound an outside clock gap by the inside span

No limiting horizontal mark is used. The signed telescoping identity
uses the path from the fastest to the slowest particle through the
other two, in the opposite middle order. -/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Recover

theorem path_bound {A B C D x y z w l r : ℝ}
    (hab : B < A) (hbc : C < B) (hcd : D < C)
    (hl : l ≤ r) (hx : l ≤ x ∧ x ≤ r) (hy : l ≤ y ∧ y ≤ r)
    (hz : l ≤ z ∧ z ≤ r)
    (he : (A-D)*w = (A-C)*x - (B-C)*y + (B-D)*z) :
    w-r ≤ r-l ∧ l-w ≤ r-l := by
  have h₁ : 0 < A-C := sub_pos.mpr (hbc.trans hab)
  have h₂ : 0 < B-C := sub_pos.mpr hbc
  have h₃ : 0 < B-D := sub_pos.mpr (hcd.trans hbc)
  have h₄ : 0 < A-D := sub_pos.mpr ((hcd.trans hbc).trans hab)
  have hu := mul_le_mul_of_nonneg_right (show B-C ≤ A-D by linarith) (sub_nonneg.mpr hl)
  constructor <;> apply le_of_mul_le_mul_left _ h₄
  · linarith only [he,hu,mul_le_mul_of_nonneg_left hx.2 h₁.le,
      mul_le_mul_of_nonneg_left hy.1 h₂.le,mul_le_mul_of_nonneg_left hz.2 h₃.le]
  linarith only [he,hu,mul_le_mul_of_nonneg_left hx.1 h₁.le,
    mul_le_mul_of_nonneg_left hy.2 h₂.le,mul_le_mul_of_nonneg_left hz.1 h₃.le]

variable {d : Diagram} {v : ℤ → ℝ} {s : Scale} {t t' X U : Clock} {θ : Ratios}
  {a b c f l r e h : ℤ}

theorem order (hd : d.Drifts v) (hm : Ranked d X) (hab : v a < v b) :
    ∀ᶠ n in atTop, X n b < X n a := by
  have hne := ne_of_apply_ne v hab.ne'
  apply hm
  rcases lt_or_gt_of_ne ((d.bij (d.hit b a)).1.ne hne) with hl|hl
  · exact hl
  have hh := hd.past hl hab
  rw [d.hit_symm hne] at hh
  exact (lt_irrefl _ hh).elim

structure Path (d : Diagram) (v : ℤ → ℝ) (l r a b c f : ℤ) : Prop where
  ab : v a < v b
  bc : v b < v c
  cf : v c < v f
  ac : l ≤ d.hit a c ∧ d.hit a c ≤ r
  mid : l ≤ d.hit b c ∧ d.hit b c ≤ r
  bf : l ≤ d.hit b f ∧ d.hit b f ≤ r

theorem Path.span (p : Path d v l r a b c f) (hd : d.Drifts v) (hm : Ranked d X)
    (hr : Layered θ t) (he : Realizes d t X U) :
    ∀ᶠ n in atTop,
      t n (d.hit a f)-t n r ≤ t n r-t n l ∧ t n l-t n (d.hit a f) ≤ t n r-t n l := by
  have hle {j} (hj : l ≤ j ∧ j ≤ r) := (hr.weak hj.1).and (hr.weak hj.2)
  filter_upwards [order hd hm p.ab,order hd hm p.bc,order hd hm p.cf,
    hr.weak (p.ac.1.trans p.ac.2),hle p.ac,hle p.mid,hle p.bf,
    he a c (ne_of_apply_ne _ (p.ab.trans p.bc).ne),
    he b c (ne_of_apply_ne _ p.bc.ne),he b f (ne_of_apply_ne _ (p.bc.trans p.cf).ne),
    he a f (ne_of_apply_ne _ ((p.ab.trans p.bc).trans p.cf).ne)]
    with n h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  apply path_bound h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [← h₈,← h₉,← h₁₀,← h₁₁]
  ring

theorem dominate (hr : Reads s t) (hp : s.Pass h l r) (hl : l ≤ r)
    (he : ∀ᶠ n in atTop, edge t n e ≤ t n r-t n l) : s.le e h := by
  obtain ⟨c,hc⟩ := hr.finite_of_pass hl hp
  by_contra hn
  obtain ⟨n,hn₁,hn₂,hn₃,hn₄⟩ := (he.and ((hr.strict (show h < h+1 by omega)).and
    ((hr.escape hn).eventually (eventually_gt_atTop (c+1)) |>.and
      (hc.eventually_lt_const (show c < c+1 by linarith))))).exists
  exact (hn₄.trans hn₃).not_ge (div_le_div_of_nonneg_right hn₁ (sub_nonneg.mpr hn₂.le))

theorem layer_dominate (hr : Layered θ t) (ho : Observes θ t')
    (hp : ho.scale.Pass h l r) (hl : l < r)
    (he : ∀ᶠ n in atTop, edge t n e ≤ t n r-t n l) : ho.scale.le e h := by
  obtain ⟨u,ε,hu,hε,hf,_⟩ := hr.data
  have hw : Thickens t u ε := hf
  apply dominate hu.reads hp hl.le
  filter_upwards [he,hw.step e,hf r l,hε] with n ha hb hc hd
  have h₁ : (l:ℝ)+1 ≤ r := by exact_mod_cast (show l+1 ≤ r by omega)
  rw [hb,hc]
  exact add_le_add ha (le_mul_of_one_le_left hd (by linarith))

theorem Path.next (p : Path d v l r a b c f) (hd : d.Drifts v) (hm : Ranked d X)
    (hr : Layered θ t) (he : Realizes d t X U)
    (ho : Observes θ t') (hp : ho.scale.Pass h l r) (hl : l < r)
    (hf : r < d.hit a f) : ho.scale.le r h := by
  apply layer_dominate hr ho hp hl
  filter_upwards [p.span hd hm hr he,hr.weak (show r+1 ≤ d.hit a f by omega)] with n hn hu
  exact (sub_le_sub_right hu _).trans hn.1

theorem Path.prev (p : Path d v l r a b c f) (hd : d.Drifts v) (hm : Ranked d X)
    (hr : Layered θ t) (he : Realizes d t X U)
    (ho : Observes θ t') (hp : ho.scale.Pass h l r) (hl : l < r)
    (hf : d.hit a f < l) : ho.scale.le (l-1) h := by
  apply layer_dominate hr ho hp hl
  filter_upwards [p.span hd hm hr he,hr.weak (show d.hit a f ≤ l-1 by omega)] with n hn hu
  rw [edge,sub_add_cancel]
  exact (sub_le_sub_left hu _).trans hn.2

end Directions.BandGap.Lift.Rank.Recover
