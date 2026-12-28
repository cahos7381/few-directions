module

public import Directions.NearMinimum.FamilyCard

/-!
# A cap cut by a tangent intersection persists under perturbation

The whole set need not be in general position at the unperturbed
parameter. An individual hidden vertex is already an interior point
of a suitable four-point subset in general position.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Moving

open Chord Filter Topology

variable {A B : Finset ℂ} {p q t u x : ℂ} {k : ℕ}

def cap (A : Finset ℂ) (p : ℂ) := A.filter (fun x => 1 < (x*conj p).re)

theorem mem_cap : x ∈ cap A p ↔ x ∈ A ∧ 1 < (x*conj p).re := mem_filter

structure Focus (A : Finset ℂ) (p : ℂ) (k : ℕ) : Prop where
  unit : Phase.UnitSet A
  size : 3 ≤ A.card
  outside : 1 < ‖p‖
  contacts : ∃ t ∈ A, ∃ u ∈ A, t ≠ u ∧ Touch p t ∧ Touch p u
  count : (cap A p).card = k

theorem Focus.hidden (a : Focus A p k) (hx : x ∈ cap A p) :
    x ∈ innerPoints (insert p A) := by
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := a.contacts
  obtain ⟨hx,hd⟩ := mem_cap.mp hx
  let S : Finset ℂ := {t,u,x}
  have hs : S ⊆ A := by simp [S,insert_subset_iff,ht,hu,hx]
  have hU : Phase.UnitSet S := fun _ h => a.unit _ (hs h)
  have hf (y) (hy : y ∈ S) (z) (hz : z ∈ S) (he : fan p y = fan p z)
      (h : Touch p y) : y = z := by
    by_contra hn
    exact only_contact (hU z hz) (hU y hy) a.outside.ne' (Ne.symm hn)
      (h.fan_eq (hU _ hy) a.outside.ne') he.symm
  have hd' (y) (hy : y ∈ S) : Touch p y ∨ y = x := by
    simp only [S,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|e
    · exact Or.inl ht'
    · exact Or.inl hu'
    exact Or.inr e
  have hg : General (insert p S) := by
    apply Filling.general_fan hU
    intro y hy z hz he
    rcases hd' y hy with h|e
    · exact hf _ hy _ hz he h
    rcases hd' z hz with h|e'
    · exact (hf _ hz _ hy he.symm h).symm
    exact e.trans e'.symm
  have hm : p ∉ S := fun h => a.outside.ne' (hU _ h)
  have htS : t ∈ insert p S := by simp [S]
  have huS : u ∈ insert p S := by simp [S]
  have hxS : x ∈ insert p S := by simp [S]
  have hsize : 3 ≤ (insert p S).card := by
    have : 1 < S.card := one_lt_card.mpr ⟨t, by simp [S], u, by simp [S],hn⟩
    rw [card_insert_of_notMem hm]
    omega
  refine mem_inner.mpr ⟨mem_insert_of_mem hx,
    interior_mono (convexHull_mono (coe_subset.mpr (insert_subset_insert p hs))) ?_⟩
  by_contra hi
  exact behind ht' hu' hn (a.unit _ ht) (a.unit _ hu) (a.unit _ hx)
    a.outside.ne' hd (mem_insert_self ..) htS huS
    (hg.vertex_of_not_interior hxS hi (hg.hull_interior hsize))

/-- A separating functional at the perturbed position would make
the reflected test point exceed the original maximum. -/
theorem persists (hs : (interior (convexHull ℝ (A : Set ℂ))).Nonempty)
    (hx : x ∈ A) (hi : x ∈ innerPoints (insert p A))
    (hq : x+(2:ℝ) • (p-q) ∈ convexHull ℝ (↑(insert p A : Finset ℂ) : Set ℂ)) :
    x ∈ innerPoints (insert q A) := by
  refine mem_inner.mpr ⟨mem_insert_of_mem hx,?_⟩
  by_contra hn
  have hs' := hs.mono (interior_mono (convexHull_mono (coe_subset.mpr (subset_insert q A))))
  obtain ⟨f,hf,hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ _) hn hs'
  have hm (y) (hy : y ∈ insert q A) := hmax y (subset_convexHull ℝ _ hy)
  have hlt : f x < f p := by
    by_contra! h
    apply support_excludes f hf _ hi
    intro y hy
    exact (mem_insert.mp hy).elim (fun e => e.symm ▸ h) (fun hy => hm _ (mem_insert_of_mem hy))
  have hp : convexHull ℝ (↑(insert p A : Finset ℂ) : Set ℂ) ⊆ {y | f y ≤ f p} := by
    apply convexHull_min _ (convex_halfSpace_le f.isLinear _)
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact le_rfl
    exact (hm _ (mem_insert_of_mem hy)).trans hlt.le
  have h : f (x+(2:ℝ) • (p-q)) ≤ f p := hp hq
  rw [map_add,map_smul,map_sub,smul_eq_mul] at h
  linarith [hm _ (mem_insert_self ..)]

theorem Focus.eventually (a : Focus A p k) :
    ∀ᶠ q in 𝓝 p, 1 < ‖q‖ ∧ cap A p ⊆ innerPoints (insert q A) := by
  have h : ∀ᶠ q in 𝓝 p, ∀ x ∈ cap A p, x ∈ innerPoints (insert q A) := by
    apply (finite_toSet (cap A p)).eventually_all.mpr
    intro x hx
    have hcont : Continuous (fun q : ℂ => x+(2:ℝ) • (p-q)) := by fun_prop
    have hi := a.hidden hx
    have hm : convexHull ℝ (↑(insert p A : Finset ℂ) : Set ℂ) ∈ 𝓝 (x+(2:ℝ) • (p-p)) := by
      rw [sub_self,smul_zero,add_zero]
      exact mem_interior_iff_mem_nhds.mp (mem_inner.mp hi).2
    have he : ∀ᶠ q in 𝓝 p, x+(2:ℝ) • (p-q) ∈ convexHull ℝ (↑(insert p A : Finset ℂ) : Set ℂ) :=
      (hcont.continuousAt (x := p)) hm
    exact he.mono fun _ hq => persists (a.unit.general.hull_interior a.size) (mem_cap.mp hx).1 hi hq
  exact ((continuous_norm.continuousAt.eventually (lt_mem_nhds a.outside)).and h).mono
    fun q hq => ⟨hq.1,fun x hx => hq.2 _ hx⟩

end Moving

end Directions
