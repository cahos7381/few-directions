/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Mahler.AQPairs

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {q x y : ℂ} {H n i : ℕ}

namespace Height

open MeasureGrowth.Alphabet Complex
variable {L : Type*} [Field L] {α x' y' : L} {K k m a : ℕ}

variable [Algebra ℚ L] {σ : Fin m → (L →ₐ[ℚ] ℂ)} {R : ℝ}

open Metric

/-- Each target has at least `a^(2*n)` distinct neighboring word pairs,
with distinctness persisting after every extension by lower digits. -/
def Rich (σ : Fin m → (L →ₐ[ℚ] ℂ)) (α : L) (R : ℝ) (K a n : ℕ) : Prop :=
  ∀ z : Fin m → ℂ, (∀ i, ‖z i‖ ≤ ‖step σ α i‖^n * R) →
    ∃ S ⊆ pairBox K α n, S.card=(a^n)^2 ∧ sepFamily α S ∧
      ∀ p∈S, ∀ i, ‖z i-place σ p.1 p.2 i‖ ≤ R

private theorem approximate_on (hs : Function.Injective (step σ α)) (R : ℝ) :
    ∃ K : ℕ, ∀ z : Fin m → ℂ, (∀ i, ‖z i‖ ≤ ‖step σ α i‖^m * R) →
      ∃ x∈box K α m, ∃ y∈box K α m, ∀ i, ‖z i-place σ x y i‖ < radius (step σ α) := by
  let V := step σ α
  let U := neighbourhood σ α (radius V)
  let S := Set.univ.pi (fun i => closedBall (0:ℂ) (‖V i‖^m*R))
  have hS : IsCompact S := isCompact_univ_pi (fun _ => isCompact_closedBall ..)
  have hu : S ⊆ ⋃ K, U K := by
    intro z _
    obtain ⟨K,h⟩ := approximate hs z
    exact Set.mem_iUnion.mpr ⟨K,neighbourhood_mem.mpr h⟩
  obtain ⟨K,hK⟩ := hS.elim_directed_cover U (fun i => neighbourhood_open σ α (radius V) i) hu
    (fun i j => ⟨max i j,neighbourhood_mono (le_max_left ..),neighbourhood_mono (le_max_right ..)⟩)
  refine ⟨K,fun z hz => ?_⟩
  have hm : z∈S := Set.mem_pi.mpr (fun i _ => by simpa [V] using hz i)
  exact neighbourhood_mem.mp (hK hm)

theorem initial (hs : Function.Injective (step σ α))
    (ha : ∀ i<a, ∀ j<a, i≠j → Apart α (i:L) (j:L)) :
    ∃ R : ℝ, 0<R ∧ ∃ K : ℕ, Rich σ α R K a m := by
  obtain ⟨S,hS,hc,hp⟩ := perturbations ha m
  let W := S ×ˢ S
  let B := fun p : L×L => ∑ i, ‖place σ p.1 p.2 i‖
  let D := ∑ p∈W, B p
  let R := radius (step σ α)+D
  have hB (p : L×L) : 0≤B p := sum_nonneg fun _ _ => norm_nonneg _
  have hD : 0≤D := sum_nonneg fun p _ => hB p
  have hd (p : L×L) (h : p∈W) (i : Fin m) : ‖place σ p.1 p.2 i‖ ≤ D :=
    (single_le_sum (fun j _ => norm_nonneg (place σ p.1 p.2 j)) (mem_univ i)).trans
      (single_le_sum (fun q _ => hB q) h)
  have hh : sepFamily α W := by
    intro p hu q hv he
    obtain ⟨h₁,h₂⟩ := mem_product.mp hu
    obtain ⟨h₃,h₄⟩ := mem_product.mp hv
    by_cases h : p.1=q.1
    · exact Or.inr (hp _ h₂ _ h₄ fun h' => he (Prod.ext h h'))
    exact Or.inl (hp _ h₁ _ h₃ h)
  obtain ⟨K,hK⟩ := approximate_on hs R
  refine ⟨R,add_pos_of_pos_of_nonneg (radius_pos _) hD,K+a,?_⟩
  intro z hz
  obtain ⟨u,hu,v,hv,he⟩ := hK z hz
  let f := fun p : L×L => (u,v)+p
  obtain ⟨h₁,h₂⟩ := sepFamily.image (α:=α) (S:=W) f
    (fun p h q h' hn => (hh p h q h' hn).shift (u,v))
  refine ⟨W.image f,?_,?_,h₂,?_⟩
  · intro p h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hq
    exact mem_product.mpr ⟨box_add hu (hS hx),box_add hv (hS hy)⟩
  · rw [h₁,card_product,hc,sq]
  intro p h i
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  have hj : z i-place σ (f q).1 (f q).2 i =
      z i-place σ u v i-place σ q.1 q.2 i := by
    simp only [f,Prod.fst_add,Prod.snd_add,place,map_add]
    ring
  rw [hj]
  exact (norm_sub_le ..).trans (add_le_add (he i).le (hd q hq i))

end Height

end ComplexGap


end Directions.Critical
