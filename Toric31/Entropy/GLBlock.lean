/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Entropy.GLTwist

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label.General

open Fibres Real
open scoped Pointwise Topology
variable {d r C L k e m M H N : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {B U W : Finset (Grid d)} {A : Finset ℂ}
variable {α β ρ y c κ t a b p D X ℓ : ℝ}

def block (q : Fin d → ℂ) (v : Fin r → ℂ) (n : Grid d) : AddSubgroup ℂ :=
  (Submodule.span ℚ (Set.range fun i => mono q n * v i)).toAddSubgroup

def score (q : Fin d → ℂ) (v : Fin r → ℂ) (A : Finset ℂ) (n : Grid d) (x : ℂ) :=
  log (size A (block q v n) x)

theorem score_nonneg (q : Fin d → ℂ) (v : Fin r → ℂ) (n : Grid d) {x : ℂ} (hx : x∈A) :
    0 ≤ score q v A n x := log_nonneg (size_one _ hx)

/-- The entropy of any finite family of disjoint blocks of an independent
vector family is bounded by the entropy along their joint span. -/
theorem block_entropy {ι τ : Type*} {w : ι × τ → ℂ} (hw : LinearIndependent ℚ w)
    (A : Finset ℂ) (I : Finset ι) :
    ∑ i ∈ I, entropy A (Dimension.flat w ({i} ×ˢ (Set.univ : Set τ))) ≤
      entropy A (Dimension.flat w ((I:Set ι) ×ˢ (Set.univ : Set τ))) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact entropy_nonnegative _ _
  | @insert i I hi ih =>
    rw [sum_insert hi, add_comm]
    refine (add_le_add_left ih _).trans (chain ?_ ?_ ?_ A)
    · intro t ht hu
      have hdis : Disjoint ((I:Set ι) ×ˢ (Set.univ : Set τ)) ({i} ×ˢ (Set.univ : Set τ)) := by
        refine Set.disjoint_left.mpr ?_
        rintro ⟨j,u⟩ ⟨hj,_⟩ ⟨hj',_⟩
        have hji : j = i := hj'
        exact hi (hji ▸ hj)
      apply (Submodule.mem_bot ℚ).mp
      rw [← disjoint_iff.mp (hw.disjoint_span_image hdis)]
      exact ⟨ht, hu⟩
    · exact Dimension.flat_mono _ (Set.prod_mono (by simp) (Set.Subset.refl _))
    · exact Dimension.flat_mono _ (Set.prod_mono (by simp) (Set.Subset.refl _))

theorem budget (hq : AlgebraicIndependent ℚ q) (hv : LinearIndependent (field q) v)
    (A : Finset ℂ) (U : Finset (Grid d)) (b : Grid d) :
    ∑ n∈U, ∑ x∈A, score q v A (n-b) x ≤ (A.card:ℝ)*log A.card := by
  let f := fun n : U => n.val-b
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (sub_left_inj.mp h)
  let w := fun p : U × Fin r => mono q (f p.1)*v p.2
  have hh := (block_entropy (axes hq hv hi) A univ).trans (entropy_ceiling _ _)
  have he (i : U) : w '' ({i} ×ˢ (Set.univ : Set (Fin r))) =
      Set.range fun j => mono q (f i)*v j := by
    ext z
    constructor
    · rintro ⟨⟨u,j⟩, ⟨hu,_⟩,rfl⟩
      have : u = i := hu
      subst u
      exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨(i,j),⟨rfl,Set.mem_univ _⟩,rfl⟩
  refine le_trans (le_of_eq ?_) hh
  rw [← Finset.sum_attach]
  refine sum_congr rfl fun n _ => ?_
  change entropy A (block q v (f n)) = entropy A
    (Dimension.flat w ({n} ×ˢ (Set.univ : Set (Fin r))))
  rw [Dimension.flat, he]
  rfl

theorem block_mul (hq : AlgebraicIndependent ℚ q) (v : Fin r → ℂ) (n : Grid d) (x : ℂ) :
    mono q n*x ∈ block q v n ↔ x ∈ Submodule.span ℚ (Set.range v) := by
  let f := LinearMap.mulLeft ℚ (mono q n)
  change f x ∈ Submodule.span ℚ (Set.range (f ∘ v)) ↔ _
  rw [Set.range_comp, ← Submodule.map_span, Submodule.mem_map]
  constructor
  · rintro ⟨y,hy,he⟩
    rwa [← mul_left_cancel₀ (mono_ne hq n) he]
  · exact fun h => ⟨x,h,rfl⟩

theorem block_transport (hq : AlgebraicIndependent ℚ q) {τ : ℂ} (ht : Stable v τ)
    (b n z : Grid d) (x : ℂ) :
    (τ*mono q b)*x ∈ block q v (n+b-z) ↔ x ∈ block q v (n-z) := by
  let u := x / mono q (n-z)
  have he : x = mono q (n-z)*u := by unfold u; field_simp [mono_ne hq]
  rw [he, show (τ*mono q b)*(mono q (n-z)*u) = mono q (n+b-z)*(τ*u) by
    rw [show n+b-z = b+(n-z) by abel, mono_add hq]; ring,
    block_mul hq, block_mul hq, ht.2]

end Label.General

end ComplexGap


end Directions.Critical
