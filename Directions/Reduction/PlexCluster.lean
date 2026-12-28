module

public import Directions.Reduction.PlexRival

/-!
# Many samples with competitive distance product
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Plex

open scoped Classical
open Wiring Jet Polynomial Vista
variable {P S A T : Finset ℂ} {x y z p q a b t v : ℂ}
  {n m k i j r : ℕ} {D E : Finset ℝ} {F G H : ℂ[X]} {Q R : ℝ[X][X]}

def controls (P : Finset ℂ) (t x : ℂ) (B : ℝ) :=
  1 ≤ B ∧ ∀ a ∈ P.erase x, ∀ y ∈ P,
    ‖project t y-project t a‖ ≤ B*‖project t x-project t a‖

theorem product_control {B : ℝ} (hc : controls P t x B)
    (ha : A ⊆ P.erase x) (hy : y ∈ P) :
    ‖gapsAt A t (project t y)‖ ≤ B^A.card * ‖gapsAt A t (project t x)‖ := by
  rw [gapsAt,gapsAt,norm_prod,norm_prod,← prod_const,← prod_mul_distrib]
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A h ih =>
    rw [prod_insert h,prod_insert h]
    have hb : 0 ≤ B := le_trans zero_le_one hc.1
    exact mul_le_mul (hc.2 a (ha (mem_insert_self ..)) y hy)
      (ih ((subset_insert _ _).trans ha)) (by positivity) (by positivity)

theorem outside (hp : Regular P) (hq : Table P Q) (ht : t.im ≠ 0)
    (hx : x ∈ P) (ha : A ⊆ P.erase x) (hs : 2*(lines P).card+3+A.card < 3*P.card)
    {B : ℝ} (hc : controls P t x B) :
    ∃ y ∈ P.erase x, y ∉ A ∧ ‖jac P t y‖^3 ≤
       (P.card:ℝ) * B^A.card * ‖jac P t x‖^3 := by
  have hx' : x ∉ A := fun h => notMem_erase _ _ (ha h)
  obtain ⟨y,hy,hh⟩ := rival hp hq ht (mem_sdiff.mpr ⟨hx,hx'⟩) hs
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  obtain ⟨hy,hya⟩ := mem_sdiff.mp hy
  refine ⟨y,mem_erase.mpr ⟨hne,hy⟩,hya,?_⟩
  have hj : gapsAt A t (project t x) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro a ha'
    exact sub_ne_zero.mpr (fun e => hx' ((injective ht e).symm ▸ ha'))
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hj)
  apply le_trans hh
  have hn : (((P \ A).erase x).card:ℝ) ≤ P.card := by
    exact_mod_cast card_le_card ((erase_subset ..).trans sdiff_subset)
  have hb : 0 ≤ B := le_trans zero_le_one hc.1
  apply le_trans (mul_le_mul_of_nonneg_left (product_control hc ha hy) (by positivity))
  rw [show (P.card:ℝ) * B^A.card * ‖jac P t x‖^3 * ‖gapsAt A t (project t x)‖ =
    P.card * ‖jac P t x‖^3 * (B^A.card * ‖gapsAt A t (project t x)‖) by ring]
  gcongr

theorem cluster (hp : Regular P) (hq : Table P Q) (ht : t.im ≠ 0)
    (hx : x ∈ P) (hs : 2*(lines P).card+3+k ≤ 3*P.card)
    {B : ℝ} (hc : controls P t x B) :
    ∃ A ⊆ P.erase x, A.card = k ∧ ∀ y ∈ A, ‖jac P t y‖^3 ≤
       (P.card:ℝ) * B^(k-1) * ‖jac P t x‖^3 := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨A,ha,he,h⟩ := ih (by omega)
    obtain ⟨y,hy,hne,hh⟩ := outside hp hq ht hx ha (by omega) hc
    refine ⟨insert y A,insert_subset hy ha,by rw [card_insert_of_notMem hne,he],?_⟩
    intro z hz
    rw [Nat.add_sub_cancel]
    rcases mem_insert.mp hz with rfl|hz
    · rwa [he] at hh
    apply le_trans (h z hz)
    have hb := hc.1
    gcongr
    omega

end Plex

end Directions
