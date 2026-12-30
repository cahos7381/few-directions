module

public import Addenda.Asymptotics.Escape28Cell

/-!
# A collision estimate for pairs in the same grid diagonal
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Classical

namespace Directions.BandGap.Escape28.Radial

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {T : Finset ι} {A : Set Plane} {f : Plane → ι} {μ : Measure Plane} [IsFiniteMeasure μ]

def part (A : Set Plane) (f : Plane → ι) (i : ι) := A ∩ f ⁻¹' {i}

def same (A : Set Plane) (f : Plane → ι) :=
  {p : Plane × Plane | p.1 ∈ A ∧ p.2 ∈ A ∧ f p.1 = f p.2}

theorem coverage (ha : MeasurableSet A) (hf : Measurable f) (ht : ∀ p ∈ A, f p ∈ T) :
    μ.real A = ∑ i ∈ T, μ.real (part A f i) := by
  have he : A = ⋃ i ∈ T, part A f i := by
    ext p
    simp only [mem_iUnion,part,mem_inter_iff,mem_preimage,mem_singleton_iff]
    exact ⟨fun hp => ⟨_,ht p hp,hp,rfl⟩,fun ⟨_,_,hp,_⟩ => hp⟩
  refine (congrArg μ.real he).trans (measureReal_biUnion_finset ?_ ?_)
  · intro i _ j _ hij
    exact disjoint_left.mpr fun p hp hq =>
      hij ((show f p = i from hp.2).symm.trans (show f p = j from hq.2))
  exact fun i _ => ha.inter (hf (measurableSet_singleton i))

theorem collision (ha : MeasurableSet A) (hf : Measurable f) (ht : ∀ p ∈ A, f p ∈ T) :
    (μ.prod μ).real (same A f) = ∑ i ∈ T, (μ.real (part A f i))^2 := by
  have he : same A f = ⋃ i ∈ T, part A f i ×ˢ part A f i := by
    ext p
    simp only [mem_iUnion,same,mem_ofPred_eq,part,mem_inter_iff,mem_preimage,
      mem_singleton_iff,mem_prod]
    exact ⟨fun ⟨hp,hq,he⟩ => ⟨_,ht _ hp,⟨hp,rfl⟩,hq,he.symm⟩,
      fun ⟨_,_,⟨hp,h₁⟩,hq,h₂⟩ => ⟨hp,hq,h₁.trans h₂.symm⟩⟩
  have hh : (↑T : Set ι).PairwiseDisjoint (fun i => part A f i ×ˢ part A f i) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun p hp hq =>
      hij ((show f p.1 = i from hp.1.2).symm.trans (show f p.1 = j from hq.1.2))
  have hm (i : ι) : MeasurableSet (part A f i) := ha.inter (hf (measurableSet_singleton i))
  rw [he,measureReal_biUnion_finset hh (fun i _ => (hm i).prod (hm i))]
  simp only [measureReal_prod_prod,sq]

theorem collision_lower (ha : MeasurableSet A) (hf : Measurable f) (ht : ∀ p ∈ A, f p ∈ T) :
    (μ.real A)^2 ≤ T.card*(μ.prod μ).real (same A f) := by
  rw [collision ha hf ht,coverage ha hf ht]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => 1) (fun i => μ.real (part A f i))

theorem collision_upper (ha : MeasurableSet A) (hf : Measurable f) (ht : ∀ p ∈ A, f p ∈ T)
    {κ : ℝ} (hκ : ∀ i ∈ T, μ.real (part A f i) ≤ κ) :
    (μ.prod μ).real (same A f) ≤ κ*μ.real A := by
  rw [collision ha hf ht,coverage ha hf ht,Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    (sq _).trans_le (mul_le_mul_of_nonneg_right (hκ i hi) measureReal_nonneg)

theorem diagonal (ha : MeasurableSet A) {F : Plane → ℕ × ℕ} (hf : Measurable F)
    {k : ℕ} (hk : 0 < k) (ht : ∀ p ∈ A, F p ∈ Finset.Icc 1 k ×ˢ Finset.Icc 1 k)
    (hκ : ∀ i ∈ Finset.Icc 1 k ×ˢ Finset.Icc 1 k, μ.real (part A F i) ≤ μ.real A/(4*k))
    {E : Set (Plane × Plane)}
    (he : ∀ p ∈ A, ∀ q ∈ A, (F p).1+(F p).2 = (F q).1+(F q).2 → F p ≠ F q → (p,q) ∈ E) :
    (μ.real A)^2 ≤ 4*k*(μ.prod μ).real ((A ×ˢ A) ∩ E) := by
  let g := fun p => (F p).1+(F p).2
  have hg : Measurable g := hf.fst.add hf.snd
  have hb (p : Plane) (hp : p ∈ A) : g p ∈ Finset.Icc 1 (2*k) := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (ht p hp)
    simp only [Finset.mem_Icc,g] at *
    omega
  have hl := collision_lower (μ := μ) ha hg hb
  rw [Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat] at hl
  have hs : same A g ⊆ ((A ×ˢ A) ∩ E) ∪ same A F := by
    rintro ⟨p,q⟩ ⟨hp,hq,hd⟩
    rcases eq_or_ne (F p) (F q) with h|h
    · exact Or.inr ⟨hp,hq,h⟩
    exact Or.inl ⟨⟨hp,hq⟩,he p hp q hq hd h⟩
  have hv := ((measureReal_mono (μ := μ.prod μ) hs).trans (measureReal_union_le _ _)).trans
    (add_le_add le_rfl (collision_upper ha hf ht hκ))
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hu := hl.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  field_simp at hu
  linarith

end Directions.BandGap.Escape28.Radial
