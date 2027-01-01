/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundarySquare
public import Odd31.Boundary.BoundaryLong

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! Transfer any lower bound on a common affine image to a planar
direction estimate. The selected line can be arbitrary. -/

open Complex

def Pattern (P : Finset ℂ) (x y : ℂ) : Prop :=
  ∃ F : PlaneMap, (∀ p, (F p).im=0 ↔ det (y-x) (p-x)=0) ∧
    (Axial (P.image F) ∨ Rows (P.image F))

structure Obstruction (A : Finset ℝ) (S : Finset ℂ) (D : Finset ℝ) : Prop where
  cover : Cover A S D
  unit : (1:ℂ)∈S
  regular : ∀ z∈S,z.re≠0
  noncol : ¬Collinear ℝ (S : Set ℂ)
  scale : ∃ z∈S, z.re≠1 ∧ z.re≠-1

variable {P Q : Finset ℂ} {x y : ℂ} {k r e : ℕ}

theorem alternatives (hp : ¬Collinear ℝ (P : Set ℂ))
    (hx : x∈P) (hy : y∈P) (hn : x≠y) (h : ¬Pattern P x y) :
    ∃ A S D, Obstruction A S D ∧ A.card = (sectionLine P x y).card ∧
      S.card = P.card - (sectionLine P x y).card ∧ D.card+1=(lines P).card := by
  obtain ⟨F,h₀,h₁,hI,hF⟩ := normalized_frame hp hn
  obtain ⟨he,hs⟩ := frame_count (P:=P) F hF
  have hh : code 1 ∈ codes (P.image F) := by
    have hu := code_sub_mem (mem_image_of_mem F hy) (mem_image_of_mem F hx)
      (F.injective.ne hn.symm)
    rwa [h₀,h₁,sub_zero] at hu
  have ht := angles_exact hh
  rw [card_lines_affine] at ht
  let U := P.image F
  have hg : ∃ z∈params U, z.re≠1 ∧ z.re≠-1 := by
    by_contra! hu
    apply h
    refine ⟨F,hF,Or.inr ?_⟩
    intro z hz
    by_cases hm : z.im=0
    · exact Or.inl hm
    right
    have hd := hu (dual z) (mem_image_of_mem dual (show z∈off U from mem_filter.mpr ⟨hz,hm⟩))
    by_contra! hf
    have hn' : (dual z).re≠1 := fun he' => hf.1 (by
      simpa only [dual,inv_inv,inv_one] using congrArg Inv.inv he')
    exact hf.2 (by simpa only [dual,inv_inv,inv_neg,inv_one] using congrArg Inv.inv (hd hn'))
  have hc : ¬Collinear ℝ (params U : Set ℂ) := by
    intro hcol
    obtain ⟨z,hz,hh',_⟩ := hg
    obtain ⟨G,hG,hu⟩ := off_axis hI hcol hz hh'
    apply h
    refine ⟨F.trans G,fun p => ?_,Or.inl ?_⟩
    · rw [AffineEquiv.trans_apply,hG,hF]
    rw [image_image] at hu
    exact hu
  refine ⟨base U,params U,(angles U).image Neg.neg,⟨fun _ hz => to_angles hz,unit_param hI,
    fun _ => nonzero,hc,hg⟩,he,hs,?_⟩
  rw [card_image_of_injective _ neg_injective]
  exact ht

theorem direction_square (hp : ¬Collinear ℝ (P : Set ℂ))
    (hx : x∈P) (hy : y∈P) (hn : x≠y)
    (hk : (sectionLine P x y).card = k) (hr : P.card-k = r)
    (he : (lines P).card ≤ k+e+1) (h : ¬Pattern P x y) :
    k*r ≤ 1200*e^2 + 20*e*r := by
  obtain ⟨A,S,D,h₀,ha,hs,hd⟩ := alternatives hp hx hy hn h
  rw [hk] at ha hs
  rw [hr] at hs
  have hu := common_square h₀.cover (r:=e) (by omega) h₀.unit h₀.regular h₀.noncol h₀.scale
  rwa [ha,hs] at hu

theorem dominant (hp : ¬Collinear ℝ (P : Set ℂ)) (hl : (lines P).card ≤ P.card+1)
    (hx : x∈P) (hy : y∈P) (hn : x≠y)
    (hk : 1210*(P.card-(sectionLine P x y).card) < (sectionLine P x y).card) :
    Pattern P x y := by
  by_contra h
  obtain ⟨A,S,D,h₀,ha,hs,hd⟩ := alternatives hp hx hy hn h
  have hu := common_linear h₀.cover (by omega) h₀.unit h₀.regular h₀.noncol h₀.scale
  omega

end Boundary

end Directions.Critical
