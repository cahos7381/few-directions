/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankCuts

/-!
# The root block is a full component of a single threshold
-/

@[expose] public section
open Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Scale

variable {s : Scale} {H a b : ℕ} {h l r x y z : ℤ}

theorem Linked.symm (hxy : s.Linked h x y) : s.Linked h y x := ⟨hxy.2,hxy.1⟩

theorem Linked.trans (hxy : s.Linked h x y) (hyz : s.Linked h y z) : s.Linked h x z := by
  constructor
  · intro k hx hz
    rcases lt_or_ge k y with hk|hk
    · exact hxy.1 k hx hk
    exact hyz.1 k hk hz
  intro k hz hx
  rcases lt_or_ge k y with hk|hk
  · exact hyz.2 k hz hk
  exact hxy.2 k hk hx

theorem Cut.extend_left (hc : s.Cut H (l-1)) (hh : s.le (l-1) h)
    (hl : l ≤ h) (hr : h < r) (ht : s.Pass h l r) : s.Cut H h := by
  obtain ⟨p,q,hp,hq,hn,hpass⟩ := hc
  refine ⟨p,max q r,by omega,by omega,by omega,?_⟩
  intro k hk hk'
  rcases lt_or_ge k q with he|he
  · exact s.trans (hpass k hk he) hh
  exact ht k (by omega) (by omega)

theorem Cut.extend_right (hc : s.Cut H r) (hh : s.le r h)
    (hl : l ≤ h) (hr : h < r) (ht : s.Pass h l r) : s.Cut H h := by
  obtain ⟨p,q,hp,hq,hn,hpass⟩ := hc
  refine ⟨min p l,q,by omega,by omega,by omega,?_⟩
  intro k hk hk'
  rcases lt_or_ge k p with he|he
  · exact ht k (by omega) (by omega)
  exact s.trans (hpass k he hk') hh

theorem Block.top (hc : s.Block H a b) (hn : 1 < a+b) :
    ∃ h : ℤ, s.Pass h (-(a:ℤ)) ((b:ℤ)-1) ∧
      ¬s.le (-(a:ℤ)-1) h ∧ ¬s.le ((b:ℤ)-1) h := by
  obtain ⟨h,hl,hr,ht⟩ := s.pass_max (-(a:ℤ)) ((b:ℤ)-1) (by omega)
  have hh := hc.inside h hl hr
  exact ⟨h,ht,fun he => hh (hc.left.extend_left he hl hr ht),
    fun he => hh (hc.right.extend_right he hl hr ht)⟩

def InBlock (a b : ℕ) (j : ℤ) : Prop := -(a:ℤ) ≤ j ∧ j < (b:ℤ)

theorem Block.component (hc : s.Block H a b) (hn : 1 < a+b) :
    ∃ h : ℤ, ∀ j : ℤ, InBlock a b j ↔ s.Linked h 0 j := by
  obtain ⟨h,ht,h₁,h₂⟩ := hc.top hn
  have hb := hc.pos
  refine ⟨h,?_⟩
  intro j
  constructor
  · rintro ⟨hl,hr⟩
    constructor <;> intro k hk hk' <;> exact ht _ (by omega) (by omega)
  intro hj
  constructor
  · by_contra! he
    exact h₁ (hj.2 _ (by omega) (by omega))
  by_contra! he
  exact h₂ (hj.1 _ (by omega) (by omega))

theorem NoRays.covers (h : s.NoRays) (j : ℤ) :
    ∀ᶠ H in atTop, InBlock (s.left H) (s.right H) j ∧ 1 < s.left H + s.right H := by
  obtain ⟨ha,hb⟩ := h.growth
  filter_upwards [ha.eventually (eventually_gt_atTop j.natAbs),
    hb.eventually (eventually_gt_atTop j.natAbs)] with H h₁ h₂
  exact ⟨⟨by omega,by omega⟩,by omega⟩

end Directions.BandGap.Lift.Rank.Scale
