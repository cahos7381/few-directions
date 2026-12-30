module

public import Lift30.Background.Rigidity.Escape28Rationalize

/-!
# A dispersed long sequence escapes every fixed rational graph
-/

@[expose] public section
noncomputable section

open Finset Filter Polynomial
open scoped Topology

namespace Directions.BandGap.Escape28.Clock

variable {x y : ℕ → ℝ} {a b : ℕ → ℚ}

theorem Flow.avoid (h : Flow x y) {P : ℝ[X]} (hp : P ≠ 0) :
    ∃ z : ℝ, P.eval z ≠ 0 ∧ ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (x ∘ f) atTop (𝓝 z) := by
  classical
  let S := (finite_setOfPred_isRoot hp).toFinset
  obtain ⟨B,hB,hb⟩ := h.bound
  obtain ⟨δ,hd,hh⟩ := h.spread.late S
  let U := {z : ℝ | ∀ u ∈ S, δ ≤ |z-u|}
  have hc : IsClosed U := by
    unfold U
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun u => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  have hf : ∃ᶠ i in atTop, x i ∈ Set.Icc (-B) B ∩ U :=
    hh.mono (fun i hu => ⟨abs_le.mp (hb i).1,hu⟩)
  obtain ⟨z,hz,f,hf',he⟩ := (isCompact_Icc.inter_right hc).tendsto_subseq' hf
  refine ⟨z,?_,f,hf',he⟩
  intro h0
  have hs : z ∈ S := by simpa [S,Polynomial.IsRoot] using h0
  have ht := hz.2 z hs
  simp only [sub_self,abs_zero] at ht
  exact hd.not_ge ht

theorem Flow.no_graph (h : Flow x y) (P Q : ℝ[X])
    (he : ∀ i : ℕ, P.eval (x i)+y i*Q.eval (x i) = 0) : P = 0 ∧ Q = 0 := by
  have hq : Q = 0 := by
    by_contra hn
    obtain ⟨z,hz,f,hf,ht⟩ := h.avoid hn
    have hp := (P.continuous.tendsto z).comp ht
    have hq := (Q.continuous.tendsto z).comp ht
    have hlim : Tendsto (fun i => y (f i)) atTop (𝓝 (-P.eval z/Q.eval z)) := by
      apply (hp.neg.div hq hz).congr'
      filter_upwards [hq.eventually_ne hz] with i hi
      exact (div_eq_iff hi).mpr (by
        change -P.eval (x (f i)) = y (f i)*Q.eval (x (f i))
        linarith [he (f i)])
    have hu := hlim.abs.eventually (gt_mem_nhds (lt_add_one _))
    have hv := (h.escape.comp hf.tendsto_atTop).eventually (eventually_gt_atTop
      (|-P.eval z/Q.eval z|+1))
    obtain ⟨i,hi,hj⟩ := (hu.and hv).exists
    exact hi.not_ge hj.le
  refine ⟨?_,hq⟩
  by_contra hn
  obtain ⟨z,hz,f,hf,ht⟩ := h.avoid hn
  obtain ⟨i,hi⟩ := (((P.continuous.tendsto z).comp ht).eventually_ne hz).exists
  exact hi (by simpa [hq] using he (f i))

theorem Flow.regular (h : Flow (fun i => a i) (fun i => b i)) (d : ℕ) : Regular a b d := by
  intro P Q _ _ he
  let g := algebraMap ℚ ℝ
  obtain ⟨hp,hq⟩ := h.no_graph (P.map g) (Q.map g) (fun i => by
    change (P.map g).eval (g (a i))+g (b i)*(Q.map g).eval (g (a i)) = 0
    rw [eval_map_apply,eval_map_apply,← map_mul,← map_add,he,map_zero])
  exact ⟨(Polynomial.map_eq_zero g).mp hp,(Polynomial.map_eq_zero g).mp hq⟩

end Directions.BandGap.Escape28.Clock
