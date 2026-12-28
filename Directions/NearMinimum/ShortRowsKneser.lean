module

public import Directions.NearMinimum.ShortRowsBoundary

/-!
# Covering by whole orbits when the product set is nearly minimal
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

structure Hull (A X W H Y : Finset G) : Prop where
  group : IsFiniteSubgroup H
  wide : A.card ≤ H.card
  ratios : ∀ a ∈ A, ∀ b ∈ A, a/b ∈ H
  sub : X ⊆ Y
  reach : ∀ y ∈ Y, ∃ x ∈ X, ∃ u ∈ H, u*x=y
  invariant : ∀ u ∈ H, ∀ y ∈ Y, u*y ∈ Y
  size : W.card=Y.card
  divisible : H.card ∣ Y.card

theorem fill_hull (hx : X'.Nonempty) (ha : 2*s<A'.card) (hw : W'=A'*X')
    (hs : W'.card≤X'.card+s) : ∃ H Y, Hull A' X' W' H Y := by
  subst W'
  let H := (A'*X').mulStabilizer
  obtain ⟨a,hu⟩ := card_pos.mp (show 0<A'.card by omega)
  have hn : A'.Nonempty := ⟨a,hu⟩
  have hp := hn.mul hx
  have hg : IsFiniteSubgroup H := ⟨one_mem_mulStabilizer hp,mul_mem_mulStabilizer hp,
    inv_mem_mulStabilizer hp⟩
  have h₁ : (A'*H).card+(X'*H).card ≤ (A'*X').card+H.card :=
    card_mul_stabilizer_add_le hn hx
  have h₂ := card_le_card (subset_mul_left A' hg.one_mem)
  have h₃ := card_le_card (subset_mul_left X' hg.one_mem)
  have hc (b) (hb : b ∈ A') : A' ⊆ translate b H := by
    intro u hu
    by_contra hn
    have he : translate b H ≠ translate u H := fun h => hn (h.symm ▸ self_mem_translate hg.one_mem)
    have h₄ : (translate b H ∪ translate u H).card ≤ (A'*H).card :=
      card_le_card (union_subset (translate_subset_mul hb) (translate_subset_mul hu))
    rw [card_union_of_disjoint (hg.disjoint_of_ne he),card_translate,card_translate] at h₄
    omega
  have h₅ := card_le_card (hc a hu)
  rw [card_translate] at h₅
  have hv : A'*X'=translate a (X'*H) := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨b,hb,x,hx,rfl⟩ := mem_mul.mp hz
      obtain ⟨h,hh,rfl⟩ := mem_translate_iff.mp (hc a hu hb)
      exact mem_translate_iff.mpr ⟨_,mul_mem_mul hx hh,by ac_rfl⟩
    rw [translate_mul]
    exact (mul_subset_mul_right (translate_subset_mul hu)).trans_eq (mul_mulStabilizer_eq_self hp)
  have he := congrArg Finset.card hv
  rw [card_translate] at he
  refine ⟨H,X'*H,⟨hg,h₅,fun b hb c hc' => shifted.mp (hc c hc' hb),
    subset_mul_left _ hg.one_mem,?_,?_,he,?_⟩⟩
  · intro y hy
    obtain ⟨x,hx,h,hh,rfl⟩ := mem_mul.mp hy
    exact ⟨x,hx,h,hh,mul_comm ..⟩
  · intro u hu y hy
    obtain ⟨x,hx,h,hh,rfl⟩ := mem_mul.mp hy
    rw [mul_left_comm]
    exact mul_mem_mul hx (hg.mul_mem hu hh)
  rw [←he]
  exact card_mulStabilizer_dvd_card hp

end Board

end CompleteViews

end Directions
