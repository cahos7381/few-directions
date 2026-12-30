/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankCoordinates

/-!
# Covariance of the canonical coordinates
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

theorem Drift.recenter {ρ : ℤ → ℤ} {v : ℝ} (h : Drift ρ v) (j k : ℤ) :
    Tendsto (fun n : ℕ => ((ρ (j+n)-k:ℤ):ℝ)/(n:ℝ)) atTop (𝓝 v) := by
  have ht : Tendsto (fun n : ℕ => j+(n:ℤ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro l
    filter_upwards [eventually_ge_atTop (l-j).toNat] with n hn
    omega
  unfold Drift at h
  have hu := h.comp (ht.mono_right atTop_le_cofinite)
  have hz := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  have hv := (hu.mul ((hz.const_mul (j:ℝ)).add_const 1)).sub (hz.const_mul (k:ℝ))
  rw [mul_zero,mul_zero,zero_add,mul_one,sub_zero] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop 0)]
    with n hn hn'
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq : (j:ℝ)+n ≠ 0 := by exact_mod_cast hn'.ne'
  simp only [Function.comp_apply,Int.cast_add,Int.cast_sub,Int.cast_natCast]
  field_simp

namespace Profile.Recenter

variable {p q : Profile} {w : Tail.Window} {e : ℤ ≃ ℤ} {i k : ℤ}

theorem hit (h : p.Recenter q w e) (hik : i ≠ k) :
    p.d.hit i k = w.1 + q.d.hit (e i) (e k) := by
  let j := q.d.hit (e i) (e k)
  have hf := (q.d.order (show j ≤ j+1 by omega) (e.injective.ne hik)).mpr
    ⟨le_rfl,by omega⟩
  have hg : Flip (p.d.rank (w.1+j)) (p.d.rank (w.1+(j+1))) i k := by
    simp only [Flip,h.ranks,sub_lt_sub_iff_right] at hf
    exact hf
  have hh := (p.d.order (by omega) hik).mp hg
  omega

theorem drift (h : p.Recenter q w e) (hp : p.Ready) (i : ℤ) : q.σ (e i) = p.σ i := by
  apply Tendsto.limsup_eq
  simp only [h.ranks]
  exact (hp.drifts i).recenter w.1 w.2

theorem sigma (h : p.Recenter q (0,k) e) (hp : p.Ready) (hq : q.Ready)
    (i : ℤ) : q.σ i = p.σ (k+i) := by
  have he : e (k+i) = i := by
    have hh := h.ranks 0 (k+i)
    simp only [hq.initial,zero_add,hp.initial] at hh
    omega
  simpa only [he] using h.drift hp (k+i)

theorem tick (h : p.Recenter q w e) (hp : p.Normal) (hq : q.Normal) (j : ℤ) :
    q.T j = p.T (w.1+j)-p.T w.1 := by
  obtain ⟨ht,a,hc⟩ := hp
  obtain ⟨ht',b,hc'⟩ := hq
  exact h.ratios.clock p.exists_clock.choose_spec ht.1 ht'.1 hc.clock hc.rate hc'.rate j

theorem motion (h : p.Recenter q w e) (hp : p.Normal) (hq : q.Normal) (hr : p.Ready) :
    Tail.Motion p.grid q.grid p.V p.U q.V q.U w e (p.T w.1)
      (q.U (e 0)-p.U 0+p.T w.1*p.V 0) := by
  have hv (i : ℤ) : q.V (e i) = p.V i := congrArg Neg.neg (h.drift hr i)
  refine ⟨h.ranks,hv,?_⟩
  intro i
  by_cases hi : i = 0
  · subst i
    ring
  have he := hq.crossing (e i) (e 0)
  rw [hv,hv,h.tick hp hq,← h.hit hi,mul_sub,← hp.crossing] at he
  linear_combination he

theorem space (h : p.Recenter q (0,k) e) (hp : p.Ready) (hq : q.Ready) (i : ℤ) :
    e (k+i) = i := by
  have hh := h.ranks 0 (k+i)
  simp only [hq.initial,zero_add,hp.initial] at hh
  omega

theorem unchanged (h : p.Recenter q (0,k) e) : q.θ = p.θ := by
  ext i j
  simpa only [zero_add] using h.ratios i j

theorem increments (h : p.Recenter q (0,k) e) (hp : p.Ready) (hq : q.Ready)
    (ht : p.Timed) (i l : ℤ) :
    q.second i-q.second l = p.second (k+i)-p.second (k+l) := by
  have hs (i : ℤ) : q.second i = p.second (k+i)-p.second k := by
    by_cases hi : i = 0
    · subst i
      simp [second,reference]
    have he₁ := h.space hp hq i
    have he₂ : e k = 0 := by simpa using h.space hp hq 0
    have hh := h.hit (show k+i ≠ k by omega)
    simp only [he₁,he₂,zero_add] at hh
    rw [ht.2.crossing,hh]
    change (q.x i-q.x 0)*dial q.θ (q.d.hit i 0) = _
    rw [← h.marks (k+i),← h.marks k,he₁,he₂,h.unchanged]
  rw [hs,hs,sub_sub_sub_cancel_right]

end Profile.Recenter
end Directions.BandGap.Lift.Rank
