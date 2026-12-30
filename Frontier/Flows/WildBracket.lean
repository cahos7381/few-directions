/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildColumns

/-!
# Strict projection brackets survive in the original finite point sets
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

open Wiring
variable {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}
  {z u : ℤ → ℝ} {g : ℕ → ℝ} {i k l j a b : ℤ}


def probe (S : ℕ → Sheet B) (w : ℕ → Tail.Window) (j i k : ℤ) (n : ℕ) :=
  level (tilt (S n).points (col S w n j)) (bead S w n i-bead S w n k)

structure RealRead (x : State B) (S : ℕ → Sheet B) (w : ℕ → Tail.Window)
    (z u : ℤ → ℝ) (g : ℕ → ℝ) : Prop where
  data : Reads x S w
  model : Recovered x z u
  pos : ∀ᶠ n in atTop, 0 < g n
  projects : Projects S w z u (watch x) g

namespace RealRead

theorem probe_limit (h : RealRead x S w z u g) (j i k : ℤ) :
    Tendsto (fun n => probe S w j i k n / g n) atTop
      (𝓝 (u i - u k - watch x j*(z i-z k))) := by
  rw [show u i-u k-watch x j*(z i-z k) =
    (u i-watch x j*z i)-(u k-watch x j*z k) by ring]
  apply (h.projects j i k).congr'
  filter_upwards [h.data.column_tilt j] with n ht
  rw [probe,ht]
  simp only [levelDiff,level,bead,Slope,Complex.sub_re,Complex.sub_im]
  ring

theorem bracket (h : RealRead x S w z u g) (he : (system B).speed x i = (system B).speed x k)
    (hl : (system B).speed x i ≠ (system B).speed x l) (a : ℤ) :
    ∀ᶠ n in atTop, Angles.Bracket (S n).points n (col S w n a)
      (bead S w n i) (bead S w n k) (bead S w n l) := by
  have hi := (h.model.equal _ _).mp he
  have hj := mt (h.model.equal _ _).mpr hl
  obtain ⟨j,b,h₁,h₂⟩ := h.model.escapes.bracket (sub_ne_zero.mpr (Ne.symm hj))
    (u l-u i) (128*|u k-u i|)
  have ht (t : ℤ) : Tendsto (fun n => |probe S w t k i n / g n|) atTop (𝓝 |u k-u i|) := by
    simpa only [hi,sub_self,mul_zero,sub_zero] using (h.probe_limit t k i).abs
  rw [← neg_mul] at h₁
  have ha := (h.probe_limit j l i).eventually_lt ((ht j).const_mul (-128)) h₁
  have hb := ((ht b).const_mul 128).eventually_lt (h.probe_limit b l i) h₂
  filter_upwards [h.data.col_close j a,h.data.col_close b a,ha,hb,h.pos] with n hj hb h₁ h₂ hp
  rw [abs_div,abs_of_pos hp,← mul_div_assoc,div_lt_div_iff_of_pos_right hp] at h₁ h₂
  exact ⟨_,_,hj,hb,h₁,h₂⟩

end RealRead

end Drawing

end Directions.BandGap.Lift.Rank.Wild
