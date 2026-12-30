/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankDiagram

/-!
# Excluding thresholds with a one-sided infinite interval

Three disjoint recurrent drift intervals suffice. In a forward ray the
inversions of the current rank order against the future drift order
would form cliques, contradicting the pattern (middle, high, low).
The backward ray is excluded by (middle, low, high).
-/

@[expose] public section
open Filter Function
open scoped Classical

namespace Directions.BandGap.Lift.Rank

variable {d : Diagram} {v : ℤ → ℝ} {s : Scale} {l x y : ℤ}

def Interleaved (v : ℤ → ℝ) : Prop :=
  ∃ a b : ℝ, (∃ᶠ i in atTop, v i < a) ∧ (∃ᶠ i in atTop, a < v i ∧ v i < b) ∧
    (∃ᶠ i in atTop, b < v i)

def Diagram.Proper (d : Diagram) : Prop := ∀ j, Tendsto (d.rank j) atTop atTop

theorem Diagram.proper_of_movement (h : ∀ j i, |d.rank j i - i| ≤ |j|+1) : d.Proper := by
  intro j
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (n+|j|+1)] with i hi
  have hu := (abs_le.mp (h j i)).1
  omega

theorem Diagram.Drifts.order (h : d.Drifts v) (hv : v x < v y) :
    ∀ᶠ j in atTop, d.rank j x < d.rank j y := by
  have hh := Tendsto.eventually_lt (h x) (h y) hv
  filter_upwards [hh.filter_mono atTop_le_cofinite,eventually_gt_atTop (0:ℤ)] with j hj hn
  have hn' : (0:ℝ) < j := by exact_mod_cast hn
  exact_mod_cast (div_lt_div_iff_of_pos_right hn').mp hj

theorem Diagram.Drifts.future (h : d.Drifts v) (hp : d.rank l x < d.rank l y)
    (hv : v y < v x) : l ≤ d.hit x y := by
  obtain ⟨j,hj,hj'⟩ := ((h.order hv).and (eventually_ge_atTop l)).exists
  exact ((d.order hj' (ne_of_apply_ne _ hp.ne)).mp (Or.inl ⟨hp,hj⟩)).1

theorem Diagram.Drifts.past (h : d.Drifts v) (hp : d.rank l x < d.rank l y)
    (hv : v x < v y) : d.hit x y < l := by
  obtain ⟨j,hj,hj'⟩ := ((h.order hv).and (eventually_gt_atTop (d.hit x y))).exists
  by_contra! hn
  have he := (d.order (hn.trans hj'.le) (ne_of_apply_ne _ hp.ne)).mpr ⟨hn,hj'⟩
  unfold Flip at he
  omega

theorem Diagram.Triangles.larger_right (ht : d.Triangles s) (hd : d.Drifts v)
    (hp : d.Proper) (hr : Interleaved v) (h : ℤ) (hn : ∃ e, ¬s.le e h) :
    ∃ r, h < r ∧ ¬ s.le r h := by
  by_contra! hh
  obtain ⟨e,hb,hmx⟩ := Int.exists_greatest_of_bdd
    ⟨h,fun z hz => le_of_not_gt (fun h => hz (hh z h))⟩ hn
  have he (k : ℤ) (hk : e < k) : s.le k h := by_contra fun hn => hk.not_ge (hmx k hn)
  let l := e+1
  obtain ⟨a,b,hl,hm,hu⟩ := hr
  obtain ⟨x,hx,hx'⟩ := hm.exists
  obtain ⟨y,hy,hxy⟩ := (hu.and_eventually ((hp l).eventually (eventually_gt_atTop (d.rank l x)))).exists
  obtain ⟨z,hz,hyz⟩ := (hl.and_eventually ((hp l).eventually (eventually_gt_atTop (d.rank l y)))).exists
  have hxz := hxy.trans hyz
  have nxy := ne_of_apply_ne _ hxy.ne
  have nxz := ne_of_apply_ne _ hxz.ne
  have nyz := ne_of_apply_ne _ hyz.ne
  have h₁ := hd.future hxz (hz.trans hx)
  have h₂ := hd.future hyz (hz.trans (hx.trans (hx'.trans hy)))
  have h₃ := hd.past hxy (hx'.trans hy)
  rw [d.hit_symm nyz] at h₂
  have hpass : s.Linked h (d.hit x z) (d.hit z y) :=
    ⟨fun k hk _ => he k (by omega),fun k hk _ => he k (by omega)⟩
  have hout := ht nxz nyz.symm nxy h hpass
  exact hb (hout.2 e (by omega) (by omega))

theorem Diagram.Triangles.larger_left (ht : d.Triangles s) (hd : d.Drifts v)
    (hp : d.Proper) (hr : Interleaved v) (h : ℤ) (hn : ∃ e, ¬s.le e h) :
    ∃ l, l < h ∧ ¬ s.le l h := by
  by_contra! hh
  obtain ⟨e,hb,hmn⟩ := Int.exists_least_of_bdd
    ⟨h,fun z hz => le_of_not_gt (fun h => hz (hh z h))⟩ hn
  have he (k : ℤ) (hk : k < e) : s.le k h := by_contra fun hn => hk.not_ge (hmn k hn)
  obtain ⟨a,b,hl,hm,hu⟩ := hr
  obtain ⟨x,hx,hx'⟩ := hm.exists
  obtain ⟨y,hy,hxy⟩ := (hl.and_eventually ((hp (e+1)).eventually (eventually_gt_atTop (d.rank (e+1) x)))).exists
  obtain ⟨z,hz,hyz⟩ := (hu.and_eventually ((hp (e+1)).eventually (eventually_gt_atTop (d.rank (e+1) y)))).exists
  have hxz := hxy.trans hyz
  have nxy := ne_of_apply_ne _ hxy.ne
  have nxz := ne_of_apply_ne _ hxz.ne
  have nyz := ne_of_apply_ne _ hyz.ne
  have h₁ := hd.past hxz (hx'.trans hz)
  have h₂ := hd.past hyz (hy.trans (hx.trans (hx'.trans hz)))
  have h₃ := hd.future hxy (hy.trans hx)
  rw [d.hit_symm nyz] at h₂
  have hpass : s.Linked h (d.hit x z) (d.hit z y) :=
    ⟨fun k _ hk => he k (by omega),fun k _ hk => he k (by omega)⟩
  have hout := ht nxz nyz.symm nxy h hpass
  exact hb (hout.1 e (by omega) (by omega))

def Scale.NoMaximum (s : Scale) : Prop := ∀ h, ∃ e, ¬s.le e h

theorem Diagram.Triangles.no_rays (ht : d.Triangles s) (hd : d.Drifts v)
    (hp : d.Proper) (hr : Interleaved v) (hn : s.NoMaximum) : s.NoRays := by
  intro h
  obtain ⟨l,hl,hl'⟩ := ht.larger_left hd hp hr h (hn h)
  obtain ⟨r,hr,hr'⟩ := ht.larger_right hd hp hr h (hn h)
  exact ⟨l,r,hl,hr,hl',hr'⟩

end Directions.BandGap.Lift.Rank
