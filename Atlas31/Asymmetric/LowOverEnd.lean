/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.LowOver
public import Atlas31.Asymmetric.LowAsymmetric

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open ShortAsym Arithmetic

variable {P Q : Finset ℂ} {K : IntermediateField ℚ ℝ}

/-- The available asymmetric models over K, grouped by their minimal fields. -/
def asymmetricOver (K : IntermediateField ℚ ℝ) (Q : Finset ℂ) : Prop :=
  Q = triangle 2 ∨
  Real.sqrt 5 ∈ K ∧ (Q = triangle g ∨ Q = pentagram g ∨ Q = Tripod.shape g g) ∨
  Real.sqrt 2 ∈ K ∧ Q = spike r ∨
  h ∈ K ∧ Q = Tripod.shape (h*h) h ∨
  Real.sqrt 3 ∈ K ∧ Q = Tripod.shape (k+k) k

theorem asymmetricOver_iff : asymmetricOver K Q ↔ Q ∈ asymmetric ∧ Over K Q := by
  constructor
  · rintro (rfl|⟨hs,rfl|rfl|rfl⟩|⟨hs,rfl⟩|⟨hs,rfl⟩|⟨hs,rfl⟩)
    all_goals refine ⟨by simp [asymmetric],?_⟩
    · exact over0 _
    · exact (over1 _).mpr hs
    · exact (over3 _).mpr hs
    · exact (over4 _).mpr hs
    · exact (over2 _).mpr hs
    · exact (over5 _).mpr hs
    exact (over6 _).mpr hs
  rintro ⟨hq,ho⟩
  simp only [asymmetric,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨(over1 _).mp ho,Or.inl rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(over2 _).mp ho,rfl⟩))
  · exact Or.inr (Or.inl ⟨(over3 _).mp ho,Or.inr (Or.inl rfl)⟩)
  · exact Or.inr (Or.inl ⟨(over4 _).mp ho,Or.inr (Or.inr rfl)⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(over5 _).mp ho,rfl⟩)))
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(over6 _).mp ho,rfl⟩)))

private theorem over_move (F : PlaneMap) (he : P.image F = Q) (ho : Over K Q) :
    Over K P := by
  obtain ⟨G,hG⟩ := ho
  refine ⟨F.trans G,?_⟩
  change ∀ s : ℝ, some s ∈ Literal.slopes (P.image (G ∘ F)) → s ∈ K
  rw [←image_image,he]
  exact hG

theorem critical_asymmetric_over_iff :
    (Critical P ∧ (¬∃ o : ℂ, ∀ z ∈ P, o+o-z ∈ P)) ∧ Over K P ↔
      ∃ F : PlaneMap, asymmetricOver K (P.image F) := by
  rw [critical_asymmetric_iff]
  constructor
  · rintro ⟨⟨Q,hQ,F,he⟩,ho⟩
    exact ⟨F,asymmetricOver_iff.mpr ⟨he.symm ▸ hQ,over_move F.symm (image_affine_symm _ _) ho⟩⟩
  rintro ⟨F,hf⟩
  obtain ⟨hq,ho⟩ := asymmetricOver_iff.mp hf
  exact ⟨⟨_,hq,F,rfl⟩,over_move F rfl ho⟩

/-- The seven-point rational triangle is the unique asymmetric class
realizable over the rationals. -/
theorem critical_asymmetric_rational_iff :
    (Critical P ∧ (¬∃ o : ℂ, ∀ z ∈ P, o+o-z ∈ P)) ∧ Over (⊥ : IntermediateField ℚ ℝ) P ↔
      ∃ F : PlaneMap, P.image F = triangle 2 := by
  rw [critical_asymmetric_over_iff]
  refine exists_congr fun F => ?_
  rw [asymmetricOver_iff]
  exact ⟨fun h => (rational_asymmetric_iff h.1).mp h.2,
    fun he => by rw [he];exact ⟨by simp [asymmetric],over0 _⟩⟩

end Directions.Critical
