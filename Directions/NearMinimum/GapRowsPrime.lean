module

public import Directions.NearMinimum.FiveTriangles

/-!
# A nontrivial period of a set of prime size
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

variable {U' V' H' M' Q' R' : Finset G} {u' v' m' q' : G}

theorem divisor (ha : IsFiniteSubgroup A') (hx : IsFiniteSubgroup X') (hs : A' ⊆ X') :
    A'.card ∣ X'.card := by
  have h := Subgroup.card_dvd_of_le (show ha.subgroup ≤ hx.subgroup from hs)
  change Nat.card ↥A' ∣ Nat.card ↥X' at h
  simpa using h

theorem stabilizes (hs : X'.Nonempty) (he : translate a' X'=translate b' X') :
    a'/b' ∈ X'.mulStabilizer := by
  rw [mem_mulStabilizer_iff hs]
  have ht : translate (a'/b') X'=X' := by
    rw [div_eq_mul_inv,mul_comm,←translate_trans,he,translate_trans,inv_mul_cancel,translate_one]
  ext y
  rw [mem_smul_finset]
  exact (mem_translate_iff.symm.trans (Iff.of_eq (congrArg (y ∈ ·) ht)))

theorem prime_cycle (hg : IsFiniteSubgroup H') (hs : X' ⊆ H') (hp : Nat.Prime X'.card)
    (hne : a'≠b') (he : translate a' X'=translate b' X') :
    X'.card ∣ H'.card ∧
      ∀ x ∈ X', ∀ y ∈ X', translate x X'=translate y X' := by
  have hx := card_pos.mp hp.pos
  let K := X'.mulStabilizer
  have hk : IsFiniteSubgroup K := ⟨one_mem_mulStabilizer hx,mul_mem_mulStabilizer hx,
    inv_mem_mulStabilizer hx⟩
  have hc : K.card=X'.card := by
    rcases (Nat.dvd_prime hp).mp (card_mulStabilizer_dvd_card hx) with h|h
    · exact (hne (div_eq_one.mp ((card_le_one.mp h.le) _ (stabilizes hx he) _ hk.one_mem))).elim
    exact h
  have hu (x) (hx' : x ∈ X') : translate x K=X' := by
    apply eq_of_subset_of_card_le
    · exact (translate_subset_mul hx').trans (mul_mulStabilizer_eq_self hx).subset
    rw [card_translate,hc]
  obtain ⟨z,hz⟩ := hx
  have hv : K ⊆ H' := by
    intro t ht
    have hm : z*t ∈ X' := (hu z hz) ▸ mem_translate ht
    have hh := hg.div_mem (hs hm) (hs hz)
    rwa [mul_div_cancel_left] at hh
  refine ⟨hc ▸ divisor hk hg hv,?_⟩
  intro x hx y hy
  rw [←hu y hy,translate_trans,mul_comm x y,←translate_trans,hu x hx,hu y hy]

end Board

end CompleteViews

end Directions
