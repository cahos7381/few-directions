/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Singleton.MiniCertProblem
public import Atlas31.Assembly.AtlasRawListed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Cert.Single.Mini

open IndexedSpokes

/-! The only surviving nonrational parameter is the positive golden root
at a half-turn of length four. -/

def modest (v : V) : Bool :=
  (v.d-v.d).vanishes && (v.x-v.x).vanishes && (v.y-v.y).vanishes

theorem same_at {v : V} {t : ℝ} {z u : ℂ} (hz : v.At t z) (hu : v.At t u)
    (hc : modest v = true) : z = u := by
  obtain ⟨d,hd,hne,hx,hy⟩ := hz
  obtain ⟨e,he,_,hu,hv⟩ := hu
  simp only [modest,Bool.and_eq_true] at hc
  obtain rfl := hd.same he hc.1.1
  exact Complex.ext (mul_left_cancel₀ hne (hx.same hu hc.1.2))
    (mul_left_cancel₀ hne (hy.same hv hc.2))

def goldZ : V.Lit := ⟨[-1],[0,1],[1,1]⟩
def goldU : V.Lit := ⟨[0,-2],[-1,-1,2],[1,1]⟩
def goldStart : Prefix := [east,north,goldZ,goldU]

theorem gold_value {t : ℝ} (ht : 0 < t) (hg : t*t-t-1 = 0) :
    Real.sqrt 5 = 2*t-1 := by
  have hn : 1 < t := by
    by_contra! h
    nlinarith only [hg,mul_nonneg ht.le (sub_nonneg.mpr h)]
  rw [show (5:ℝ) = (2*t-1)^2 by nlinarith only [hg],Real.sqrt_sq (by linarith)]

theorem gold_model {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {t : ℝ}
    (H : C.SingleMini l w) (ht : 0 < t) (h : Fits w t (atIndex goldStart) goldStart.length)
    (hg : t*t-t-1 = 0) : miniShape 4 w = Atlas.model Atlas.raw2 := by
  have h₂ : goldZ.val.At t (w 2) := h 2 (by decide)
  have h₃ : goldU.val.At t (w 3) := h 3 (by decide)
  have he : w 2 = ⟨t-2,t-1⟩ := by
    refine same_at h₂ ?_ (by decide +kernel)
    apply make <;> norm_num [goldZ,plug] <;> nlinarith only [ht,hg]
  have hf : w 3 = ⟨2-2*t,1⟩ := by
    refine same_at h₃ ?_ (by decide +kernel)
    apply make <;> norm_num [goldU,plug] <;> nlinarith only [ht,hg]
  have h₀ : w 0 = Atlas.V.eval 5 ⟨1,0,0,0,1⟩ := by
    rw [H.first]
    apply Complex.ext <;> norm_num [Atlas.V.eval]
  have h₁ : w 1 = Atlas.V.eval 5 ⟨0,0,1,0,1⟩ := by
    rw [H.second]
    apply Complex.ext <;> norm_num [Atlas.V.eval]
  have hx : w 2 = Atlas.V.eval 5 ⟨-3,1,-1,1,2⟩ := by
    rw [he]
    apply Complex.ext <;> norm_num [Atlas.V.eval,gold_value ht hg] <;> ring
  have hy : w 3 = Atlas.V.eval 5 ⟨1,-1,1,0,1⟩ := by
    rw [hf]
    apply Complex.ext <;> norm_num [Atlas.V.eval,gold_value ht hg]
    ring
  change doubled [w 0,w 1,w 2,w 3].toFinset = _
  rw [h₀,h₁,hx,hy]
  rfl

theorem by_golden (b : Mode) (e : List ℤ) (c : Refutation)
    (hc : ruledOut b e goldStart true c = true) : Closed b e goldStart := by
  intro C l w t H h hm
  by_cases hg : t*t-t-1 = 0
  · rw [show C.s=4 from hm,gold_model H.window H.pos h hg]
    exact Atlas.raw_listed _ (by simp [Atlas.raw])
  exact False.elim (ruled_out hc H h hm (fun _ => hg))

end Cert.Single.Mini

end Directions.Critical
