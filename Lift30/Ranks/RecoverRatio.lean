module

public import Lift30.Ranks.RecoverMaximum

/-! # No fixed horizontal distance collapses relative to another one -/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Recover

variable {d : Diagram} {v : ℤ → ℝ} {t X U : Clock} {θ : Ratios} {i j k : ℤ}

theorem Between.outside (h : Between v) (hij : v i < v j) {S : Set ℤ} (hs : S.Finite) :
    ∃ l, v i < v l ∧ v l < v j ∧ l ∉ S := by
  by_contra! hn
  let T := {l | v i < v l ∧ v l < v j}
  have ht : T.Finite := hs.subset fun _ hx => hn _ hx.1 hx.2
  obtain ⟨l,hl,hm⟩ := Set.Finite.exists_maximalFor v T ht (h hij)
  obtain ⟨p,hp,hp'⟩ := h hl.2
  exact hp.not_ge (hm (show p ∈ T from ⟨hl.1.trans hp,hp'⟩) hp.le)

structure Sight (d : Diagram) (v : ℤ → ℝ) (θ : Ratios) (t X U : Clock) : Prop where
  peaks : Peaks θ
  data : Layered θ t
  marks : Ranked d X
  full : Realizes d t X U
  clean : d.Matching
  drifts : d.Drifts v
  distinct : Injective v
  rich : Between v

def rel (X : Clock) (i j k : ℤ) (n : ℕ) := (X n i-X n k)/(X n j-X n k)

def time (d : Diagram) (θ : Ratios) (i j : ℤ) := dial θ (d.hit i j)

namespace Sight

variable (h : Sight d v θ t X U)
include h

theorem apart (hne : i ≠ j) : ∀ᶠ n in atTop, X n i-X n j ≠ 0 := by
  rcases lt_or_gt_of_ne (h.distinct.ne hne) with hv|hv
  · exact (order h.drifts h.marks hv).mono fun _ hl => sub_ne_zero.mpr hl.ne'
  exact (order h.drifts h.marks hv).mono fun _ hl => sub_ne_zero.mpr hl.ne

theorem finite (i a : ℤ) : {l | time d θ l i = dial θ a}.Finite := by
  let S := {l | l ≠ i ∧ time d θ l i = dial θ a}
  have he : (d.hit i '' S).Finite := by
    obtain ⟨_,ho⟩ := h.data.observes
    apply (h.peaks.fiber ho a).subset
    rintro _ ⟨l,hl,rfl⟩
    rw [Set.mem_ofPred,d.hit_symm hl.1.symm]
    exact hl.2
  have hs : S.Finite := he.of_finite_image fun _ hx _ hy hh =>
    h.clean hx.1.symm hy.1.symm hh
  exact (hs.insert i).subset fun l hl => or_iff_not_imp_left.mpr fun hn => ⟨hn,hl⟩

theorem inside (hik : i ≠ k) {S : Set ℤ} (hs : S.Finite) :
    ∃ l, l ∉ S ∧ l ≠ k ∧ ∀ᶠ n in atTop, |X n l-X n k| ≤ |X n i-X n k| := by
  rcases lt_or_gt_of_ne (h.distinct.ne hik) with hv|hv
  · obtain ⟨l,ha,hb,hn⟩ := h.rich.outside hv hs
    refine ⟨l,hn,ne_of_apply_ne _ hb.ne,?_⟩
    filter_upwards [order h.drifts h.marks ha,order h.drifts h.marks hb] with n h₁ h₂
    rw [abs_of_pos (sub_pos.mpr h₂),abs_of_pos (sub_pos.mpr (h₂.trans h₁))]
    exact sub_le_sub_right h₁.le _
  obtain ⟨l,ha,hb,hn⟩ := h.rich.outside hv hs
  refine ⟨l,hn,ne_of_apply_ne _ ha.ne',?_⟩
  filter_upwards [order h.drifts h.marks ha,order h.drifts h.marks hb] with n h₁ h₂
  rw [abs_of_neg (sub_neg.mpr h₁),abs_of_neg (sub_neg.mpr (h₂.trans h₁))]
  exact neg_le_neg (sub_le_sub_right h₂.le _)

theorem gaps (a b : ℤ) :
    Tendsto (lag t (pivot θ) a b) atTop (𝓝 (dial θ b-dial θ a)) := by
  have hc := h.data.calibrate (pivot_peak h.peaks.1)
  apply ((hc b).sub (hc a)).congr'
  filter_upwards with n
  simp only [lag,← sub_div,sub_sub_sub_cancel_right]

theorem identity (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∀ᶠ n in atTop, rel X i j k n * lag t (pivot θ) (d.hit i j) (d.hit i k) n =
      lag t (pivot θ) (d.hit i j) (d.hit j k) n := by
  filter_upwards [h.full.triangle hij hjk hik,h.apart hjk] with n he hn
  unfold rel lag
  rw [← mul_div_assoc,div_mul_eq_mul_div,he,mul_div_cancel_left₀ _ hn]

theorem no_collapse (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Tendsto (rel X i j k) atTop (𝓝 0) := by
  intro ht
  obtain ⟨l,hl,hlk,hb⟩ := h.inside hik ((h.finite j (d.hit j k)).insert j)
  have hlj : l ≠ j := fun he => hl (Or.inl he)
  have hn : time d θ l j ≠ time d θ j k := fun he => hl (Or.inr he)
  have hu : Tendsto (rel X l j k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero] at ht ⊢
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
    filter_upwards [hb] with n he
    simp only [Function.comp_apply,rel,abs_div]
    exact div_le_div_of_nonneg_right he (abs_nonneg _)
  have ho := (hu.mul (h.gaps (d.hit l j) (d.hit l k))).congr' (h.identity hlj hjk hlk)
  have he := tendsto_nhds_unique (h.gaps (d.hit l j) (d.hit j k)) ho
  rw [zero_mul,sub_eq_zero] at he
  exact hn he.symm

theorem quotient (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hn : time d θ i k ≠ time d θ i j) :
    Tendsto (rel X i j k) atTop
      (𝓝 ((time d θ j k-time d θ i j)/(time d θ i k-time d θ i j))) := by
  have hh := h.gaps (d.hit i j) (d.hit i k)
  apply ((h.gaps (d.hit i j) (d.hit j k)).div hh (sub_ne_zero.mpr hn)).congr'
  filter_upwards [h.identity hij hjk hik,hh.eventually_ne (sub_ne_zero.mpr hn)] with n he hu
  exact (div_eq_iff hu).mpr he.symm

theorem relative (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hne : time d θ i k ≠ time d θ j k) :
    Tendsto (rel X i j k) atTop
      (𝓝 ((time d θ j k-time d θ i j)/(time d θ i k-time d θ i j))) := by
  apply h.quotient hij hjk hik
  intro he
  have hn : time d θ j k ≠ time d θ j i := by
    rw [show time d θ j i = time d θ i j by unfold time; rw [d.hit_symm hij.symm],← he]
    exact hne.symm
  have hu := h.quotient hij.symm hik hjk hn
  rw [show time d θ j i = time d θ i j by unfold time; rw [d.hit_symm hij.symm],
    he,sub_self,zero_div] at hu
  exact h.no_collapse hjk hik hu

end Sight

end Directions.BandGap.Lift.Rank.Recover
