module

public import Addenda.Incidence.TripleExtremal

/-!
# A rotation-invariant finite test independent of the pole radius
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Triple

open Atoms Frequency

variable {K : ℕ} {i j : Mark} {S T : Finset Mark}

def tests (A : Finset ℂ) (p : ℂ) :=
  (powersetCard 4 A).filter fun X => moment X p (productOf X) = 0 ∧ ¬splitQuad X p

theorem mem_tests : X ∈ tests A p ↔ X ⊆ A ∧ X.card = 4 ∧
    moment X p (productOf X) = 0 ∧ ¬splitQuad X p := by
  simp only [tests,mem_filter,mem_powersetCard,and_assoc]

theorem test_eq (q : Pair O A u (-u)) (ha : 5 ≤ A.card) (hs : B ⊆ A) :
    remainder B u = tests B (code u) := by
  ext X
  rw [mem_rem,mem_tests]
  refine and_congr_right fun hb => and_congr_right fun hc => and_congr_left fun _ => ?_
  obtain ⟨a,b,c,d,hab,_,_,_,_,hcd,hX⟩ := card_eq_four.mp hc
  rw [moment_four (fun _ h => q.unit _ (hs (hb h))) hc hX]
  exact q.vertex_sum ha (hb.trans hs) hc hX hab hcd

def rotate (z : ℂ) (X : Finset ℂ) := X.image (z*·)

theorem rot_inv (hz : z ≠ 0) (X : Finset ℂ) : rotate z⁻¹ (rotate z X) = X := by
  simp [rotate,image_image,Function.comp_def,hz]

theorem rot_n (hz : z ≠ 0) (X : Finset ℂ) : (rotate z X).card = X.card :=
  card_image_of_injective _ (fun _ _ e => mul_left_cancel₀ hz e)

theorem rot_split (z : ℂ) (he : splitQuad X p) : splitQuad (rotate z X) (z^2*p) := by
  rcases he with he|⟨a,b,c,d,he,h₁,h₂⟩
  · left
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨-a,he _ ha,mul_neg ..⟩
  right
  exact ⟨z*a,z*b,z*c,z*d,by simp [rotate,he],by linear_combination z^2*h₁,by linear_combination z^2*h₂⟩

theorem rot_moment (hz : z ≠ 0) (hc : X.card = 4) (p : ℂ) :
    moment (rotate z X) (z^2*p) (productOf (rotate z X)) = z^3*moment X p (productOf X) := by
  have hi : Set.InjOn (z*·) ↑X := fun _ _ _ _ e => mul_left_cancel₀ hz e
  rw [moment,moment,productOf,productOf,rotate,prod_image hi,sum_image hi,sum_image hi]
  rw [prod_mul_distrib,prod_const,hc,←mul_sum]
  simp only [mul_inv,←mul_sum]
  field_simp

theorem rot_test (hz : z ≠ 0) (hx : X ∈ tests A p) :
    rotate z X ∈ tests (rotate z A) (z^2*p) := by
  obtain ⟨hs,hc,he,hn⟩ := mem_tests.mp hx
  refine mem_tests.mpr ⟨image_mono _ hs,by rwa [rot_n hz],by rw [rot_moment hz hc,he,mul_zero],?_⟩
  intro h
  have ht := rot_split z⁻¹ h
  rw [rot_inv hz,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hz)] at ht
  exact hn ht

theorem rot_le (hz : z ≠ 0) (A : Finset ℂ) (p : ℂ) :
    (tests A p).card ≤ (tests (rotate z A) (z^2*p)).card :=
  card_le_card_of_injOn (rotate z) (fun _ hx => rot_test hz hx)
    (Function.LeftInverse.injective (rot_inv hz)).injOn

theorem rot_count (hz : z ≠ 0) (A : Finset ℂ) (p : ℂ) :
    (tests (rotate z A) (z^2*p)).card = (tests A p).card := by
  have ht := rot_le (inv_ne_zero hz) (rotate z A) (z^2*p)
  rw [rot_inv hz,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hz)] at ht
  exact Nat.le_antisymm ht (rot_le hz A p)

end Triple

end Trace

end Directions
