/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SwingRows

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

namespace Table

def pushed (T : Table) (a n i j k : ℕ) (ρ s : ℝ) :=
  sec (primitive T.f a n)
    (T.pull i j (T.v (T.y k)) (s-ρ)) (T.pull i j (T.v (T.y k)) (s+ρ))

variable {T : Table} {a n l i j k : ℕ} {H δ h s ρ : ℝ}

theorem Shift.single (u : T.Shift a n l H δ h i j) (hρ : 0 < ρ) (hb : inBand s ρ)
    (hz : T.zone l i k) :
    |(T.pushed a n i j k ρ s - T.pull i j (T.v (T.y k)) s) -
      (smooth T.f a n ρ (s+h) - (s+h))| ≤
        (40*δ/ρ) * (flat T.f a n + 1/n) := by
  have ht := abs_le.mp u.small
  have ha : 1/4 ≤ s-ρ ∧ s-ρ ≤ 3/4 := ⟨hb.1,by linarith only [hb.2,hρ]⟩
  have hc : 1/4 ≤ s+ρ ∧ s+ρ ≤ 3/4 := ⟨by linarith only [hb.1,hρ],hb.2⟩
  have hx : 0 < s+h-ρ ∧ s+h-ρ < 1 := by constructor <;> linarith only [ha,ht]
  have hy : 0 < s+h+ρ ∧ s+h+ρ < 1 := by constructor <;> linarith only [hc,ht]
  have hm : s-ρ < s+ρ := by linarith
  have hh := (T.validVelocity k).strict i j hm
  have hd := residual_bound T.mono u.pair.sample.pos u.normal.start u.normal.stop
  have h₁ : |s+h-ρ - T.pull i j (T.v (T.y k)) (s-ρ)| ≤ 20*δ := by
    rw [abs_sub_comm,show s+h-ρ=s-ρ+h by ring]
    exact u.pull_near hz (by constructor <;> linarith only [ha])
  have h₂ : |s+h+ρ - T.pull i j (T.v (T.y k)) (s+ρ)| ≤ 20*δ := by
    rw [abs_sub_comm,show s+h+ρ=s+ρ+h by ring]
    exact u.pull_near hz (by constructor <;> linarith only [hc])
  have he := hd.move (add_nonneg (flat_nonneg ..) (by positivity))
    hx hy (u.interior hz ha) (u.interior hz hc) (by linarith) hh h₁ h₂
  have hp : (T.pull i j (T.v (T.y k)) (s-ρ) + T.pull i j (T.v (T.y k)) (s+ρ))/2 =
      T.pull i j (T.v (T.y k)) s := by unfold pull;ring
  rw [residual_smooth _ _ _ _ hρ,residual_sec _ _ _ hh,hp,abs_sub_comm,
    show s+h+ρ-(s+h-ρ) = 2*ρ by ring] at he
  refine he.trans (le_of_eq ?_)
  ring

theorem Pair.sum_input (u : T.Pair a n l H i j) (hn : T.Normal a n)
    (hρ : 0 < ρ) (hb : inBand s ρ) :
    |(∑ k ∈ T.selected a n l i, ramp (s-ρ) (s+ρ) (T.f (T.across j k))) -
      ∑ k ∈ T.selected a n l i, T.pushed a n i j k ρ s| ≤
      testCost l ρ * T.rows.defect a n (T.x i) := by
  let w := fun t v => T.pull i j v t
  have hw : ∀ k ∈ T.selected a n l i, ρ/4 ≤
      w (s+ρ) (T.rows.v k) - w (s-ρ) (T.rows.v k) :=
    fun k _ => (T.validVelocity k).thick i j s hρ
  have hu : ∀ t : ℝ, 0 ≤ t ∧ t ≤ 1 → Side.Stable (T.selected a n l i) T.rows.v (w t) :=
    fun t ht k _ k' _ => u.pull_lipschitz hn (T.validVelocity k) (T.validVelocity k') ht
  have hv : bin l (T.v (T.y i)) ∈ range (2^l) := (mem_product.mp (T.rows.key_mem l i)).2
  have ht := Side.moving_ramp (R:=T.rows) (a:=a) (n:=n) (x:=T.x i)
    (u:=w (s-ρ)) (v:=w (s+ρ)) T.mono hρ hv hw
    (hu _ (by constructor <;> linarith only [hb.1,hb.2,hρ]))
    (hu _ (by constructor <;> linarith only [hb.1,hb.2,hρ]))
  have he : ∀ k ∈ T.selected a n l i, ramp (s-ρ) (s+ρ) (T.f (T.across j k)) =
      ramp (w (s-ρ) (T.rows.v k)) (w (s+ρ) (T.rows.v k)) (T.f k) := by
    intro k hk
    have hh := (T.validVelocity k).ramp i j (s:=s-ρ) (t:=s+ρ) (T.f (T.across j k))
    rw [u.pull_across (selected_iff.mp hk).2] at hh
    exact hh.symm
  rw [sum_congr rfl he]
  exact ht

end Table

end Directions.BandGap.Lift.Polar
