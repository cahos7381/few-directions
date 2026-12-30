/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.SplitEvent

/-!
# Consistency of the refined sweep on every triple
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection

open Wiring Function
variable {P : Finset ℂ} {x y z p q : ℂ} {i j B : ℕ}

theorem moment_strict (hx : x ∈ P) (hy : y ∈ P) (hz : p ∈ P) (hq : q ∈ P)
    (hxy : x ≠ y) (hpq : p ≠ q) (hs : slope x y < slope p q) :
    moment P x y < moment P p q := by
  have ha : Event P (moment P x y) x y := ⟨hx,hy,hxy,rfl⟩
  have hb : Event P (moment P p q) p q := ⟨hz,hq,hpq,rfl⟩
  have hm : tick P x y < tick P p q := Grid.rank_strict ha.mem hs
  rw [ha.base.at_tick,hb.base.at_tick] at hm
  exact lt_of_not_ge (fun h => hm.not_ge (Nat.div_le_div_right h))

theorem Clean.between (hp : Clean P) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (h₁ : x.re < y.re) (h₂ : y.re < z.re) :
    (moment P x y < moment P x z ∧ moment P x z < moment P y z) ∨
    (moment P y z < moment P x z ∧ moment P x z < moment P x y) := by
  have h₃ := h₁.trans h₂
  have ha := ne_of_apply_ne Complex.re h₁.ne
  have hb := ne_of_apply_ne Complex.re h₂.ne
  have hc := ne_of_apply_ne Complex.re h₃.ne
  have he := hp.level_eq hx hy ha
  have hf := hp.level_eq hy hz hb
  rcases lt_trichotomy (slope x y) (slope y z) with h|h|h
  · left
    refine ⟨moment_strict hx hy hx hz ha hc ((level_lt_right h₃).1.mp ?_),
      moment_strict hx hz hy hz hc hb ((level_lt_right h₃).2.mp ?_)⟩
    · rw [he]; exact (level_lt_right h₂).1.mpr h
    rw [← hf]; exact (level_lt_right h₁).2.mpr h
  · left
    rw [← h] at hf
    have hg : slope x z = slope x y :=
      le_antisymm (le_of_not_gt fun ht => ((level_lt_right h₃).1.mpr ht).ne (he.trans hf))
        (le_of_not_gt fun ht => ((level_lt_right h₃).2.mpr ht).ne (he.trans hf).symm)
    have hl := prior_lt hx h₁ he
    have hr := prior_lt hy h₂ hf
    unfold moment tick offset
    rw [hg,← h]
    omega
  right
  refine ⟨moment_strict hy hz hx hz hb hc ((level_lt_right h₃).1.mp ?_),
    moment_strict hx hz hx hy hc ha ((level_lt_right h₃).2.mp ?_)⟩
  · rw [← hf]; exact (level_lt_right h₁).1.mpr h
  rw [he]; exact (level_lt_right h₂).2.mpr h

def beforeAt (P : Finset ℂ) (i : ℕ) (x y : ℂ) :=
  x.re < y.re ∧ i ≤ moment P x y ∨ y.re < x.re ∧ moment P x y < i

def prev (P : Finset ℂ) (i : ℕ) (x : ℂ) := P.filter fun y => beforeAt P i y x

def spot (P : Finset ℂ) (i : ℕ) (x : ℂ) : ℤ := (prev P i x).card

theorem beforeAt_irrefl (P : Finset ℂ) (i : ℕ) (x : ℂ) : ¬beforeAt P i x x := by
  simp [beforeAt]

theorem Clean.trans (hp : Clean P) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hxy : beforeAt P i x y) (hyz : beforeAt P i y z) : beforeAt P i x z := by
  by_cases h : x = z
  · subst z
    unfold beforeAt at *
    rw [moment_symm P y x] at hyz
    rcases hxy with ⟨a,b⟩|⟨a,b⟩ <;> rcases hyz with ⟨c,d⟩|⟨c,d⟩ <;>
      first | exact False.elim (a.not_gt c) | omega
  rcases lt_or_gt_of_ne (hp.re_ne hx hz h) with h|h
  · left
    refine ⟨h,?_⟩
    rcases hxy with ⟨a,b⟩|⟨a,b⟩ <;> rcases hyz with ⟨c,d⟩|⟨c,d⟩
    · have := hp.between hx hy hz a c
      omega
    · have := hp.between hx hz hy h c
      rw [moment_symm P z y] at this
      omega
    · have := hp.between hy hx hz a h
      rw [moment_symm P y x] at this
      omega
    exact False.elim (h.not_gt (c.trans a))
  right
  refine ⟨h,?_⟩
  rcases hxy with ⟨a,b⟩|⟨a,b⟩ <;> rcases hyz with ⟨c,d⟩|⟨c,d⟩
  · exact False.elim (h.not_gt (a.trans c))
  · have := hp.between hz hx hy h a
    rw [moment_symm P z x,moment_symm P z y] at this
    omega
  · have := hp.between hy hz hx c h
    rw [moment_symm P y x,moment_symm P z x] at this
    omega
  have := hp.between hz hy hx c a
  rw [moment_symm P z x,moment_symm P z y,moment_symm P y x] at this
  omega

end Directions.BandGap.Lift.Rank.Projection
