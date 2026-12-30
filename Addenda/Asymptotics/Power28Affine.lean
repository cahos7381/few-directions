module

public import Addenda.Asymptotics.Power28Finite
public import Directions.Reduction.BandGapCloudNormal
public import Directions.Conic.PencilAll

/-!
# Affine finite power estimates for real planar configurations
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open Wiring Wiring.Sectors Filter
open scoped Topology

variable {P : Finset ℂ} {c : ℝ}

theorem make_sample (hg : General P) (hn : 2 < P.card) (hx : ¬ Chief P 2)
    (hm : ((lines P).card:ℝ) ≤ c*P.card) :
    ∃ F : PlaneMap, Sample (P.image F) c := by
  obtain ⟨F,hF,hI⟩ := plane_normalization hg hn
  refine ⟨F,card_pos.mp ?_,hF,hI,fun h => hx (ViewPencils.pull_chief F h),?_⟩
  · rw [card_image_of_injective _ F.injective]
    omega
  rwa [card_lines_affine,card_image_of_injective _ F.injective]

/-- For every fixed ratio below two, all sufficiently large configurations
outside the principal conic alternative satisfy the four estimates in one
isotropic affine image. The constants may depend on the loss tolerance k,
but the exponents are fixed before k. -/
theorem uniform_affine (hc : c < 2) :
    ∃ A H : ℕ, 0 < A ∧ 0 < H ∧ ∃ α η : ℝ, 0 < α ∧ 0 < η ∧
      ∀ k : ℕ, 0 < k → ∃ K N : ℕ, 0 < K ∧ ∀ P : Finset ℂ, General P →
        N ≤ P.card → ¬ Chief P 2 → ((lines P).card:ℝ) ≤ c*P.card →
        ∃ F : PlaneMap, Sample (P.image F) c ∧
          ∀ L ≥ K, Bounds (P.image F) A H L k α η := by
  obtain ⟨A,H,hA,hH,α,η,hα,hη,hb⟩ := uniform_bounds hc
  refine ⟨A,H,hA,hH,α,η,hα,hη,?_⟩
  intro k hk
  obtain ⟨K,hK,N,hN⟩ := hb k hk
  refine ⟨K,max 3 N,hK,?_⟩
  intro P hg hn hx hm
  obtain ⟨F,hF⟩ := make_sample hg (by omega) hx hm
  exact ⟨F,hF,hN _ hF (by rw [card_image_of_injective _ F.injective]; omega)⟩

/-- For each configuration the normalizing map can be chosen before the
divergent coefficient. The selected centers and labels then work for all
fixed loss tolerances, with a common sample threshold across the class. -/
theorem uniform_sequence (hc : c < 2) :
    ∃ A H : ℕ, 0 < A ∧ 0 < H ∧ ∃ α η : ℝ, 0 < α ∧ 0 < η ∧
      ∀ (S : ℕ → Finset ℂ), (∀ i, General (S i)) → (∀ i, 2 < (S i).card) →
        (∀ i, ¬ Chief (S i) 2) → (∀ i, ((lines (S i)).card:ℝ) ≤ c*(S i).card) →
        Tendsto (fun i => (S i).card) atTop atTop →
        ∃ F : ℕ → PlaneMap, (∀ i, Sample ((S i).image (F i)) c) ∧
          ∀ M : ℕ → ℕ, Tendsto M atTop atTop → ∀ k : ℕ, 0 < k →
            ∀ᶠ i in atTop, Bounds ((S i).image (F i)) A H (M i) k α η := by
  obtain ⟨A,H,hA,hH,α,η,hα,hη,hb⟩ := uniform_bounds hc
  refine ⟨A,H,hA,hH,α,η,hα,hη,?_⟩
  intro S hg hn hx hm hs
  choose F hF using fun i => make_sample (hg i) (hn i) (hx i) (hm i)
  refine ⟨F,hF,?_⟩
  intro M hM k hk
  obtain ⟨K,_,N,hN⟩ := hb k hk
  filter_upwards [hM.eventually (eventually_ge_atTop K),hs.eventually (eventually_ge_atTop N)]
    with i hi hsi
  exact hN _ (hF i) (by rwa [card_image_of_injective _ (F i).injective]) (M i) hi

end Directions.BandGap.Escape28.Power28

