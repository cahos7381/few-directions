/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Boundary.IsoRoot

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Lattice
open Real
open scoped Pointwise Topology
variable {d m n k : ℕ} {a b c x y z t : ℝ}

variable {I J K : Finset ℤ} {F G H : ℤ → ℝ}

/-- A finite layer-cake argument for two summands with a common normalized
maximum. A superlevel pair forces both adjacent output levels. -/
theorem two_layers
    (hf : ∀ i ∈ I, 0 ≤ F i ∧ F i ≤ 1) (hg : ∀ j ∈ J, 0 ≤ G j ∧ G j ≤ 1)
    (hh : ∀ k ∈ K, 0 ≤ H k) (hi : ∃ i ∈ I, F i = 1) (hj : ∃ j ∈ J, G j = 1)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ i ∈ I, ∀ j ∈ J, t ≤ F i → t ≤ G j →
      (i+j ∈ K ∧ t ≤ H (i+j)) ∧ (i+j+1 ∈ K ∧ t ≤ H (i+j+1))) :
    (∑ i ∈ I, F i) + (∑ j ∈ J, G j) ≤ ∑ k ∈ K, H k := by
  let T := I.image F ∪ J.image G ∪ K.image H
  have ht : ∀ t ∈ T, 0 ≤ t := by
    intro t ht
    rcases mem_union.mp ht with ht | ht
    · rcases mem_union.mp ht with ht | ht
      · obtain ⟨i, h, rfl⟩ := mem_image.mp ht
        exact (hf i h).1
      · obtain ⟨j, h, rfl⟩ := mem_image.mp ht
        exact (hg j h).1
    · obtain ⟨k, h, rfl⟩ := mem_image.mp ht
      exact hh k h
  have hF : ∀ i ∈ I, F i ∈ T := fun _ hm => mem_union_left _ (mem_union_left _
    (mem_image_of_mem _ hm))
  have hG : ∀ j ∈ J, G j ∈ T := fun _ hm => mem_union_left _ (mem_union_right _
    (mem_image_of_mem _ hm))
  have hH : ∀ k ∈ K, H k ∈ T := fun _ hm => mem_union_right _ (mem_image_of_mem _ hm)
  obtain ⟨μ, hμ, hm⟩ := Simplex.layer_weights T ht
  rw [Simplex.layer_sum hm hF, Simplex.layer_sum hm hG, Simplex.layer_sum hm hH,
    ← sum_add_distrib]
  apply sum_le_sum
  intro t ht'
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hμ t ht')
  let I' := I.filter fun i => t ≤ F i
  let J' := J.filter fun j => t ≤ G j
  let K' := K.filter fun k => t ≤ H k
  suffices I'.card + J'.card ≤ K'.card by exact_mod_cast this
  by_cases h₁ : t ≤ 1
  · obtain ⟨i, hi, he⟩ := hi
    obtain ⟨j, hj, he'⟩ := hj
    have hI : I'.Nonempty := ⟨i, mem_filter.mpr ⟨hi, he.symm ▸ h₁⟩⟩
    have hJ : J'.Nonempty := ⟨j, mem_filter.mpr ⟨hj, he'.symm ▸ h₁⟩⟩
    apply adjacent hI hJ
    intro a ha b hb
    obtain ⟨ha, ha'⟩ := mem_filter.mp ha
    obtain ⟨hb, hb'⟩ := mem_filter.mp hb
    obtain ⟨hl, hu⟩ := h t (ht t ht') a ha b hb ha' hb'
    exact ⟨mem_filter.mpr hl, mem_filter.mpr hu⟩
  · have hi' : I' = ∅ := eq_empty_of_forall_notMem fun i h => by
      obtain ⟨hi, he⟩ := mem_filter.mp h
      exact h₁ (he.trans (hf i hi).2)
    have hj' : J' = ∅ := eq_empty_of_forall_notMem fun j h => by
      obtain ⟨hj, he⟩ := mem_filter.mp h
      exact h₁ (he.trans (hg j hj).2)
    simp [hi', hj']

private theorem scale_step (hd : 0 < d) (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : root d x + root d y ≤ root d z) (h₁ : t ≤ x/a^d) (h₂ : t ≤ y/b^d) :
    t ≤ z/(a+b)^d := by
  have ht' := root_nonneg d ht
  have ha' : root d t * a ≤ root d x := (le_root hd (by positivity) hx).mpr (by
    rw [mul_pow, root_pow hd ht]
    exact (le_div_iff₀ (by positivity)).mp h₁)
  have hb' : root d t * b ≤ root d y := (le_root hd (by positivity) hy).mpr (by
    rw [mul_pow, root_pow hd ht]
    exact (le_div_iff₀ (by positivity)).mp h₂)
  have hxy := (add_le_add ha' hb').trans h
  rw [← mul_add, le_root hd (by positivity) hz, mul_pow, root_pow hd ht] at hxy
  exact (le_div_iff₀ (by positivity)).mpr hxy

theorem aggregate (hd : 0 < d) (hi : I.Nonempty) (hj : J.Nonempty)
    (hf : ∀ i ∈ I, 0 < F i) (hg : ∀ j ∈ J, 0 < G j) (hh : ∀ k ∈ K, 0 ≤ H k)
    (h : ∀ i ∈ I, ∀ j ∈ J,
      (i+j ∈ K ∧ root d (F i) + root d (G j) ≤ root d (H (i+j))) ∧
      (i+j+1 ∈ K ∧ root d (F i) + root d (G j) ≤ root d (H (i+j+1)))) :
    root (d+1) (∑ i ∈ I, F i) + root (d+1) (∑ j ∈ J, G j) ≤
      root (d+1) (∑ k ∈ K, H k) := by
  obtain ⟨i, hi', hF⟩ := I.exists_max_image F hi
  obtain ⟨j, hj', hG⟩ := J.exists_max_image G hj
  let a := root d (F i)
  let b := root d (G j)
  have ha : 0 < a := root_pos d (hf i hi')
  have hb : 0 < b := root_pos d (hg j hj')
  have ha' : a^d = F i := root_pow hd (hf i hi').le
  have hb' : b^d = G j := root_pow hd (hg j hj').le
  apply holder_step d ha hb (sum_nonneg fun i h => (hf i h).le)
    (sum_nonneg fun j h => (hg j h).le) (sum_nonneg hh)
  simp only [div_eq_mul_inv, sum_mul]
  simp only [← div_eq_mul_inv]
  apply two_layers
  · intro i' h'
    exact ⟨div_nonneg (hf _ h').le (by positivity),
      (div_le_one (by positivity)).mpr (by rw [ha']; exact hF i' h')⟩
  · intro j' h'
    exact ⟨div_nonneg (hg _ h').le (by positivity),
      (div_le_one (by positivity)).mpr (by rw [hb']; exact hG j' h')⟩
  · exact fun k h => div_nonneg (hh _ h) (by positivity)
  · exact ⟨i, hi', by rw [ha', div_self (hf _ hi').ne']⟩
  · exact ⟨j, hj', by rw [hb', div_self (hg _ hj').ne']⟩
  · intro t ht u hu v hv h₁ h₂
    obtain ⟨⟨hm, hp⟩, ⟨hm', hp'⟩⟩ := h u hu v hv
    have hx := (hf u hu).le
    have hy := (hg v hv).le
    exact ⟨⟨hm, scale_step hd ht ha hb hx hy (hh _ hm) hp h₁ h₂⟩,
      ⟨hm', scale_step hd ht ha hb hx hy (hh _ hm') hp' h₁ h₂⟩⟩

end Lattice

end ComplexGap


end Directions.Critical
