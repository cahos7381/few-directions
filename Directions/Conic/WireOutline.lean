module

public import Directions.Conic.WireClip

/-!
# The original polygon gives the unique largest conic trace
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

variable {R T L H W D B₁ : ℕ} {I : Finset ℕ} {a₀ a₁ : ℕ × ℂ}
namespace Local

open LinearBound
variable {h : ℕ} {F : PlaneMap}

theorem only_circle (hs : A⊆P) (hu : ∀ x∈A, ‖F.symm x‖=1)
    (ho : ∀ x∈P, x∉A → 1 < |x.im|) (hi : ∀ x, (F x).im=x.im)
    (ha : P.card+5≤2*A.card) : OnConic A ∧
      ∀ Y⊆P, A.card≤Y.card → OnConic Y → Y=A := by
  refine ⟨OnEllipse.onConic ⟨F.symm,hu⟩,?_⟩
  intro Y hy hl hq
  have ht : 5≤((Y.image F.symm)∩(A.image F.symm)).card := by
    have h₁ := card_union_add_card_inter Y A
    have h₂ := card_le_card (union_subset hy hs)
    have h₃ : (Y∩A).image F.symm⊆Y.image F.symm∩A.image F.symm :=
      subset_inter (image_mono _ inter_subset_left) (image_mono _ inter_subset_right)
    apply le_trans _ (card_le_card h₃)
    rw [card_image_of_injective _ F.symm.injective]
    omega
  have hc := circle_determines ht (fun x hx => by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact hu _ hz) (hq.image_affine F.symm)
  apply eq_of_subset_of_card_le _ hl
  intro x hx
  by_contra hn
  have hh := abs_im_le_norm (F.symm x)
  have he := hi (F.symm x)
  rw [AffineEquiv.apply_symm_apply] at he
  rw [←he,hc _ (mem_image_of_mem _ hx)] at hh
  exact (ho x (hy hx) hn).not_ge hh

structure Case (P A : Finset ℂ) (n k h : ℕ) : Prop where
  sub : A⊆P
  reg : Regular P
  size : P.card=n
  gap : A.card+2*k=n
  base : (lines A).card=h
  before : Prefix A P
  dirs : (lines P).card=(k+1)*h+k^2
  conic : OnConic A
  maximal : ∀ Y⊆P, A.card≤Y.card → OnConic Y → Y=A

end Local

end Wiring

end Directions
