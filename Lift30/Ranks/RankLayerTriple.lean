/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankLayer

/-!
# The comparison triangles survive a uniform subdivision of clock gaps

On the scale of an arbitrary auxiliary gap, the subdivision size belongs
to the unit interval. Any subsequential limit suffices to transfer a
single relation between three labels.
-/

@[expose] public section
noncomputable section
open Filter Function
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

variable {θ : Ratios} {t s X U : Clock} {ε : ℕ → ℝ} {e : ℤ} {v : ℤ → ℝ} {d : Diagram}

def Thickens (t s : Clock) (ε : ℕ → ℝ) :=
  ∀ i j : ℤ, ∀ᶠ n in atTop, s n i-s n j = t n i-t n j+((i:ℝ)-j)*ε n

theorem Thickens.step (h : Thickens t s ε) (e : ℤ) :
    ∀ᶠ n in atTop, edge s n e = edge t n e+ε n := by
  simpa only [edge,Int.cast_add,Int.cast_one,add_sub_cancel_left,one_mul] using h (e+1) e

theorem Thickens.adjust (h : Thickens t s ε) (e i j : ℤ) :
    ∀ᶠ n in atTop, lag s e i j n - ((j:ℝ)-i) * (ε n / edge s n e) =
      (t n j-t n i)/edge s n e := by
  filter_upwards [h j i] with n hn
  change (s n j-s n i)/edge s n e - _ = _
  rw [hn,add_div,mul_div_assoc,add_sub_cancel_right]

theorem Layered.triangles (h : Layered θ t) (hr : Observes θ s) (he : Realizes d t X U)
    (hv : ∀ x, Tendsto (fun n => X n x) atTop (𝓝 (v x))) (hi : Injective v) :
    d.Triangles hr.scale := by
  intro x y z hxy hyz hxz e hlink
  obtain ⟨s',ε,hs,hε,hf,_⟩ := h.data
  have hu : Thickens t s' ε := hf
  let f := fun n => ε n / edge s' n e
  have hb : ∀ᶠ n in atTop, f n ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [hs.pos e,hε,hu.step e,h.weak (show e ≤ e+1 by omega)] with n hn ha he hw
    refine ⟨div_nonneg ha hn.le,(div_le_one hn).mpr ?_⟩
    rw [he]
    exact le_add_of_nonneg_left (sub_nonneg.mpr hw)
  obtain ⟨a,_,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  have ht := hφ.tendsto_atTop
  have ho : Observes θ (s' ∘ φ) := ⟨fun h => ht.eventually (hs.strict h),
    fun e h => (hs.read e h).comp ht⟩
  obtain ⟨c,hc⟩ := hs.reads.finite_of_linked hlink
  let i := d.hit x y
  let j := d.hit y z
  let k := d.hit x z
  have hp := ((hv x).sub (hv z)).comp ht
  have hn := sub_ne_zero.mpr (hi.ne hxz)
  have hq := (((hv y).sub (hv z)).comp ht).div hp hn
  have hj : Tendsto (fun n => (t (φ n) j-t (φ n) i)/edge s' (φ n) e)
      atTop (𝓝 (c-((j:ℝ)-i)*a)) := by
    apply ((hc.comp ht).sub (ha.const_mul ((j:ℝ)-i))).congr'
    exact ht.eventually (hu.adjust e i j)
  apply ho.reads.linked_iff.mpr
  refine ⟨_,((hq.mul hj).add (ha.const_mul ((k:ℝ)-i))).congr' ?_⟩
  filter_upwards [hp.eventually_ne hn,ht.eventually (he.triangle hxy hyz hxz),
    ht.eventually (hu.adjust e i k)] with n hd hg hk
  change X (φ n) x-X (φ n) z ≠ 0 at hd
  change (X (φ n) y-X (φ n) z)/(X (φ n) x-X (φ n) z) *
    ((t (φ n) j-t (φ n) i)/edge s' (φ n) e) +
      ((k:ℝ)-i) * (ε (φ n)/edge s' (φ n) e) = lag s' e i k (φ n)
  change (X (φ n) x - X (φ n) z) * (t (φ n) k-t (φ n) i) =
    (X (φ n) y - X (φ n) z) * (t (φ n) j-t (φ n) i) at hg
  rw [← mul_div_assoc,div_mul_eq_mul_div,← hg,mul_div_cancel_left₀ _ hd,← hk,sub_add_cancel]

end Directions.BandGap.Lift.Rank
