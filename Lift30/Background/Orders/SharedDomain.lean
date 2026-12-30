module

public import Lift30.Background.Orders.SharedTwo

/-!
# All useful endpoints for a representative in a pair of colours
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B I U : Finset ℂ} {p q x u v : ℂ} {n D h : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

def watched (P Q A B : Finset ℂ) (p : ℂ) :=
  (if p ∈ P then B else ∅) ∪ (if p ∈ Q then A else ∅)

def domain (P Q A B : Finset ℂ) (p : ℂ) :=
  watched P Q A B p ∪ negs (watched P Q A B (-p))

theorem watched_mem :
    x ∈ watched P Q A B p ↔ p ∈ P ∧ x ∈ B ∨ p ∈ Q ∧ x ∈ A := by
  by_cases h : p ∈ P <;> by_cases k : p ∈ Q <;> simp [watched,h,k]

theorem domain_mem :
    x ∈ domain P Q A B p ↔ (p ∈ P ∧ x ∈ B ∨ p ∈ Q ∧ x ∈ A) ∨
      (-p ∈ P ∧ -x ∈ B ∨ -p ∈ Q ∧ -x ∈ A) := by
  rw [domain,mem_union,mem_negs,watched_mem,watched_mem]

theorem domain_neg : x ∈ domain P Q A B (-p) ↔ -x ∈ domain P Q A B p := by
  rw [domain_mem,domain_mem,neg_neg,neg_neg,or_comm]

theorem domain_swap : domain Q P B A p = domain P Q A B p := by
  ext x
  rw [domain_mem,domain_mem]
  tauto

theorem Near.poles (a : Near P Q A B n D C₀) :
    ∃ I, Poles (P ∪ Q) (A ∪ B) I D := by
  have hc := a.main.almost_full a.near
  obtain ⟨I,hi,hj,hc'⟩ := representatives _ hc.ge
  have he : I.image symmetry = (((P ∪ Q) \ (A ∪ B)).erase 0).image symmetry :=
    eq_of_subset_of_card_le (image_mono _ hi) (by rw [card_image_of_injOn hj,hc,hc'])
  refine ⟨I,hi,hj,hc',?_⟩
  intro x hx
  have hu := mem_image_of_mem symmetry hx
  rw [←he] at hu
  obtain ⟨y,hy,he⟩ := mem_image.mp hu
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with rfl|he
  · exact Or.inl hy
  exact Or.inr (he ▸ hy)

theorem Near.left (a : Near P Q A B n D C₀) : A ⊆ P :=
  a.trace.subset.trans inter_subset_left

theorem Near.watched (a : Near P Q A B n D C₀) (ho : ‖p‖ ≠ 1)
    (hx : x ∈ Duo.watched P Q A B p) : fan p x ∈ crossCodes P Q := by
  rcases watched_mem.mp hx with ⟨hp,hx⟩|⟨hp,hx⟩
  · have hn : p ≠ x := fun h => ho (h.symm ▸ a.main.onCurve _ (mem_union_right _ hx))
    exact mem_cross.mpr ⟨p,hp,x,a.swap.left hx,hn,code_sub_swap ..⟩
  have hn : x ≠ p := fun h => ho (h ▸ a.main.onCurve _ (mem_union_left _ hx))
  exact mem_cross.mpr ⟨x,a.left hx,p,hp,hn,rfl⟩

theorem Near.seen (a : Near P Q A B n D C₀) (ho : ‖p‖ ≠ 1) :
    (domain P Q A B p).image (fan p) ⊆ crossCodes P Q := by
  apply image_subset_iff.mpr
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · exact a.watched ho hx
  have he := a.watched (p := -p) (by rwa [norm_neg]) (mem_negs.mp hx)
  rwa [Filling.neg_fan,neg_neg] at he

end Duo

end Directions
