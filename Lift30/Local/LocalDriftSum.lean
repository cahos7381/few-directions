module

public import Lift30.Local.LocalLimits

/-!
# Averaging the displacement error of two marked particles

A compactly supported continuous test has a uniform affine modulus
with arbitrarily small intercept. The two errors are paid separately
on the two copies of the rank window.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {X : Type*} [MetricSpace X]

theorem affine_modulus {G : X → ℝ} (hc : Continuous G) (hs : HasCompactSupport G)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : X, |G x-G y| ≤ ε+C*dist x y := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (hs.uniformContinuous_of_continuous hc) ε he
  obtain ⟨R,hR,hr⟩ := (hs.isCompact_range hc).isBounded.exists_pos_norm_le
  refine ⟨2*R/δ,by positivity,fun x y => ?_⟩
  rcases lt_or_ge (dist x y) δ with h|h
  · rw [← Real.dist_eq]
    exact le_trans (hd h).le (le_add_of_nonneg_right (by positivity))
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*R/δ by positivity)
  rw [div_mul_cancel₀ _ hδ.ne'] at hh
  have hx := hr _ (mem_range_self x)
  have hy := hr _ (mem_range_self y)
  rw [Real.norm_eq_abs] at hx hy
  linarith only [he,hh,hx,hy,abs_sub (G x) (G y)]

variable {I : Type*}

theorem square_error_sum (W : Finset I) (g : I → ℝ) (ε C : ℝ) :
    (∑ p ∈ W ×ˢ W, (ε+C*(g p.1+g p.2))) =
    W.card^2*ε + 2*W.card*C*(∑ i ∈ W, g i) := by
  rw [Finset.sum_product]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  ring

theorem square_error_bound {W : Finset I} (S : Finset (I × I))
    {g : I → ℝ} {ε C : ℝ} {A B : I × I → ℝ}
    (he : 0 ≤ ε) (hc : 0 ≤ C) (hg : ∀ i ∈ W, 0 ≤ g i)
    (h : ∀ p ∈ S, A p ≠ B p → p.1 ∈ W ∧ p.2 ∈ W ∧ |A p-B p| ≤ ε+C*(g p.1+g p.2)) :
    |(∑ p ∈ S, A p)-(∑ p ∈ S, B p)| ≤ W.card^2*ε+2*W.card*C*(∑ i ∈ W, g i) := by
  classical
  let T := S ∩ (W ×ˢ W)
  rw [← Finset.sum_sub_distrib,← square_error_sum W g ε C]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have hsub : (∑ p ∈ T, |A p-B p|) = ∑ p ∈ S, |A p-B p| := by
    apply Finset.sum_subset (show T ⊆ S from Finset.inter_subset_left)
    intro p hp hn
    by_cases heq : A p = B p
    · simp [heq]
    obtain ⟨h₁,h₂,_⟩ := h p hp heq
    exact (hn (Finset.mem_inter.mpr ⟨hp,Finset.mem_product.mpr ⟨h₁,h₂⟩⟩)).elim
  rw [← hsub]
  have hpos (p : I × I) (hp : p ∈ W ×ˢ W) : 0 ≤ ε+C*(g p.1+g p.2) :=
    add_nonneg he (mul_nonneg hc (add_nonneg
      (hg _ (Finset.mem_product.mp hp).1) (hg _ (Finset.mem_product.mp hp).2)))
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (show T ⊆ W ×ˢ W from Finset.inter_subset_right) (fun p hp _ => hpos p hp))
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hp',hp''⟩ := Finset.mem_inter.mp hp
  by_cases heq : A p = B p
  · rw [heq,sub_self,abs_zero]
    exact hpos _ hp''
  exact (h p hp' heq).2.2

theorem square_error_normalized {W : Finset I} (S : Finset (I × I))
    {g : I → ℝ} {ε C N R : ℝ} {A B : I × I → ℝ}
    (hn : 0 < N) (hw : W.card/N ≤ R)
    (he : 0 ≤ ε) (hc : 0 ≤ C) (hg : ∀ i ∈ W, 0 ≤ g i)
    (h : ∀ p ∈ S, A p ≠ B p → p.1 ∈ W ∧ p.2 ∈ W ∧ |A p-B p| ≤ ε+C*(g p.1+g p.2)) :
    |(∑ p ∈ S, A p)/N^2-(∑ p ∈ S, B p)/N^2| ≤
      R^2*ε+2*R*C*((∑ i ∈ W, g i)/N) := by
  rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg N)]
  apply le_trans (div_le_div_of_nonneg_right (square_error_bound S he hc hg h) (sq_nonneg N))
  have h₀ : 0 ≤ (W.card:ℝ)/N := by positivity
  have h₁ : 0 ≤ (∑ i ∈ W, g i)/N := div_nonneg (Finset.sum_nonneg hg) hn.le
  calc
    _ = (W.card/N)^2*ε+2*(W.card/N)*C*((∑ i ∈ W, g i)/N) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ h₀ (h₀.trans hw)).mpr hw) he)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (by norm_num)) hc) h₁)

theorem mean_pair_drift {ι : Type*} {l : Filter ι} {G : X → ℝ}
    (hc : Continuous G) (hs : HasCompactSupport G)
    {A B : ι → I × I → X} {N : ι → ℝ} (S : ι → Finset (I × I))
    {W : ι → Finset I} {g : ι → I → ℝ} {R : ℝ}
    (hn : ∀ i, 0 < N i) (hR : 0 < R) (hw : ∀ i, (W i).card/N i ≤ R)
    (hg : ∀ i, ∀ j ∈ W i, 0 ≤ g i j)
    (ht : Tendsto (fun i => (∑ j ∈ W i, g i j)/N i) l (𝓝 0))
    (h : ∀ i, ∀ p ∈ S i, G (A i p) ≠ G (B i p) →
      p.1 ∈ W i ∧ p.2 ∈ W i ∧ dist (A i p) (B i p) ≤ g i p.1+g i p.2) :
    Tendsto (fun i => (∑ p ∈ S i, G (A i p))/(N i)^2 -
      (∑ p ∈ S i, G (B i p))/(N i)^2) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let η := (ε/2)/R^2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C,hC,hm⟩ := affine_modulus hc hs hη
  have hh := ht.const_mul (2*R*C)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_lt_const (half_pos he)] with i hi
  rw [Real.dist_eq,sub_zero]
  refine lt_of_le_of_lt (square_error_normalized (S i) (hn i) (hw i) hη.le hC (hg i) ?_) ?_
  · intro p hp hne
    obtain ⟨h₁,h₂,h₃⟩ := h i p hp hne
    exact ⟨h₁,h₂,(hm _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ hC))⟩
  rw [show R^2*η = ε/2 from mul_div_cancel₀ _ (pow_ne_zero _ hR.ne')]
  linarith only [hi]

end Directions.BandGap.Lift
