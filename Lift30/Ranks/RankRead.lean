/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankDiagram

/-!
# Components of a threshold are exactly the pairs of clock labels
# at finite normalized time separation
-/

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

abbrev Clock := ℕ → ℤ → ℝ

def lag (t : Clock) (h x y : ℤ) (n : ℕ) : ℝ :=
  (t n y - t n x) / (t n (h+1) - t n h)

def FiniteLag (t : Clock) (h x y : ℤ) : Prop :=
  ∃ c : ℝ, Tendsto (lag t h x y) atTop (𝓝 c)

structure Reads (s : Scale) (t : Clock) : Prop where
  strict : ∀ {x y : ℤ}, x < y → ∀ᶠ n in atTop, t n x < t n y
  finite : ∀ {e h}, s.le e h → FiniteLag t h e (e+1)
  escape : ∀ {e h}, ¬ s.le e h → Tendsto (lag t h e (e+1)) atTop atTop

variable {t : Clock} {s : Scale} {h x y z : ℤ}

theorem FiniteLag.symm (hxy : FiniteLag t h x y) : FiniteLag t h y x := by
  obtain ⟨c,hc⟩ := hxy
  refine ⟨-c,hc.neg.congr' ?_⟩
  filter_upwards with n
  simp only [lag,← neg_div,neg_sub]

theorem FiniteLag.trans (hxy : FiniteLag t h x y) (hyz : FiniteLag t h y z) :
    FiniteLag t h x z := by
  obtain ⟨a,ha⟩ := hxy
  obtain ⟨b,hb⟩ := hyz
  refine ⟨a+b,(ha.add hb).congr' ?_⟩
  filter_upwards with n
  unfold lag
  ring

theorem Reads.weak (hr : Reads s t) (hxy : x ≤ y) : ∀ᶠ n in atTop, t n x ≤ t n y := by
  rcases hxy.eq_or_lt with rfl|hxy
  · exact Eventually.of_forall fun _ => le_rfl
  exact (hr.strict hxy).mono fun _ he => he.le

theorem Reads.finite_of_pass (hr : Reads s t) (hxy : x ≤ y) (hp : s.Pass h x y) :
    FiniteLag t h x y := by
  suffices ∀ k : ℕ, s.Pass h x (x+k) → FiniteLag t h x (x+k) by
    have he : x+((y-x).toNat:ℤ) = y := by omega
    exact (he ▸ this (y-x).toNat : s.Pass h x y → FiniteLag t h x y) hp
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨0,?_⟩
    unfold lag
    simpa only [Nat.cast_zero,add_zero,sub_self,zero_div] using
      (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc]
    intro hh
    exact (ih (fun i hi hj => hh i hi (by omega))).trans
      (hr.finite (hh (x+k) (by omega) (by omega)))

theorem Reads.finite_of_linked (hr : Reads s t) (hp : s.Linked h x y) :
    FiniteLag t h x y := by
  rcases le_total x y with he|he
  · exact hr.finite_of_pass he hp.1
  exact (hr.finite_of_pass he hp.2).symm

theorem Reads.pass_of_finite (hr : Reads s t) (hf : FiniteLag t h x y) : s.Pass h x y := by
  obtain ⟨c,hc⟩ := hf
  intro e hx hy
  by_contra he
  have hh := (hr.escape he).eventually (eventually_gt_atTop (c+1))
  obtain ⟨n,hn,hg,ha,hb,hd⟩ := (hh.and
    ((hc.eventually_lt_const (lt_add_one _)).and ((hr.weak hx).and
      ((hr.weak (show e+1 ≤ y by omega)).and (hr.strict (show h < h+1 by omega)))))).exists
  apply (hg.trans hn).not_ge
  exact div_le_div_of_nonneg_right (sub_le_sub hb ha) (sub_nonneg.mpr hd.le)

theorem Reads.linked_iff (hr : Reads s t) : s.Linked h x y ↔ FiniteLag t h x y :=
  ⟨hr.finite_of_linked,fun hf => ⟨hr.pass_of_finite hf,hr.pass_of_finite hf.symm⟩⟩

end Directions.BandGap.Lift.Rank
