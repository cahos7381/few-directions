module

public import Directions.Conic.FourEquiv
public import Directions.Occupancy.DivisorFormula

/-!
# Counting all affine classes at the endpoint

The full four-polygon models contribute exactly two classes. If 3 divides
the polygon size h there are also deletions of 2h/3 points from a
double model of order 7h/3. The two contributions are disjoint.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Symmetry Phase

variable {P : Finset ℂ} {p x : ℂ} {k h t : ℕ}

theorem InModel.deletion (he : InModel P p k) :
    ∃ D ⊆ rim k, D.card + P.card = 2*k+1 ∧ affineClass P = shapeOf k D := by
  obtain ⟨F, hf, hs⟩ := he.embedding
  have hp : 0 ∈ P.image F := hf ▸ mem_image_of_mem F he.centre
  let D := model k \ P.image F
  have hd : D ⊆ rim k := fun z hz => (mem_insert.mp (mem_sdiff.mp hz).1).resolve_left
    (by rintro rfl; exact (mem_sdiff.mp hz).2 hp)
  have heq : Directions.deletion k D = P.image F := Finset.sdiff_sdiff_eq_self hs
  have hcard := card_deletion he.odd hd
  rw [heq, card_image_of_injective _ F.injective] at hcard
  exact ⟨D, hd, hcard, by rw [shapeOf, heq, affineClass_image]⟩

open scoped Classical in
def endpointExtra (h : ℕ) : Finset (Set (Finset ℂ)) :=
  if 3 ∣ h then (powersetCard (2*(h/3)) (rim (7*(h/3)))).image (shapeOf (7*(h/3))) else ∅

def endpointCount (h : ℕ) : ℕ :=
  2 + if 3 ∣ h then orbitCount (7*(h/3)) (2*(h/3)) else 0

theorem endpoint_order (ho : Odd h) (hd : 3 ∣ h) : Odd (7*(h/3)) := by
  obtain ⟨j, hj⟩ := ho
  exact ⟨7*(h/6)+3, by omega⟩

theorem endpointExtra_iff {C : Set (Finset ℂ)} (ho : Odd h) :
    C ∈ endpointExtra h ↔ ∃ k : ℕ, Odd k ∧ 3*k = 7*h ∧
      ∃ D ⊆ rim k, D.card + 4*h = 2*k ∧ shapeOf k D = C := by
  classical
  unfold endpointExtra
  split
  next hd =>
    rw [mem_image]
    constructor
    · rintro ⟨D, hD, rfl⟩
      obtain ⟨hs, ht⟩ := mem_powersetCard.mp hD
      exact ⟨_, endpoint_order ho hd, by omega, D, hs, by omega, rfl⟩
    · rintro ⟨k, _, hl, D, hs, ht, rfl⟩
      rw [show 7*(h/3) = k by omega]
      exact ⟨D, mem_powersetCard.mpr ⟨hs, by omega⟩, rfl⟩
  next hd =>
    simp only [notMem_empty, false_iff]
    rintro ⟨k, _, hl, _⟩
    omega

theorem not_extra (hh : 3 ≤ h) (ho : Odd h) (he : Eighth x) :
    affineClass (four h x) ∉ endpointExtra h := by
  intro hc
  obtain ⟨k, hk, hl, D, hd, ht, hf⟩ := (endpointExtra_iff ho).mp hc
  exact class_not_deletion hh ho he hk hl hd (by omega) hf.symm

theorem endpoint_in (hh : 3 ≤ h) (ho : Odd h) (he : Eighth x) :
    affineClass (four h x) ∈ shapes (4*h+1) (7*h) := by
  obtain ⟨hn, hg, hi, hm⟩ := four_spec hh ho he
  exact ⟨_, 0, hn, hg, hi, hm, rfl⟩

open scoped Classical in
theorem endpoint_shapes (hn : threshold ≤ 4*h+1) (ho : Odd h) (hx : x^2 = I) :
    shapes (4*h+1) (7*h) =
      ↑(insert (affineClass (four h x)) (insert (affineClass (four h (-x))) (endpointExtra h))) := by
  classical
  have hh : 3 ≤ h := by have := threshold_ge; omega
  have he : Eighth x := Or.inl hx
  ext C
  simp only [Finset.mem_coe, Finset.mem_insert, endpointExtra_iff ho]
  constructor
  · rintro ⟨P, p, hc, hg, hi, hm, rfl⟩
    rcases classification_closed (P := P) (by omega) hg hi (by omega) with ⟨k, hs⟩ | ⟨j, hs⟩
    · obtain ⟨D, hd, ht, hf⟩ := hs.deletion
      have := hs.directions
      exact Or.inr (Or.inr ⟨k, hs.odd, by omega, D, hd, by omega, hf.symm⟩)
    · have hj : j = h := by have := hs.size; omega
      subst j
      obtain ⟨F, y, _, hy, hf⟩ := hs.image
      have hclass := class_pair ho.pos hy hx
      rw [← hf, affineClass_image] at hclass
      exact hclass.imp_right Or.inl
  · rintro (rfl | rfl | ⟨k, hk, hl, D, hd, ht, rfl⟩)
    · exact endpoint_in hh ho he
    · exact endpoint_in hh ho he.neg
    · obtain ⟨hg, hi, hm, _⟩ := deletion_admissible (by omega) hk hd (by omega)
      have hc := card_deletion hk hd
      exact ⟨_, 0, by omega, hg, hi, by omega, rfl⟩

open scoped Classical in
theorem deletion_classes (hk : 3 ≤ k) (ho : Odd k) (ht : 2*t < k) :
    ((powersetCard t (rim k)).image (shapeOf k)).card = orbitCount k t := by
  unfold orbitCount
  rw [← cyclic_eq ho.pos, ← reflection_eq, ← fixed_total ho,
    ← burnside hk ho ht, Nat.mul_div_cancel _ (by omega)]

theorem endpointExtra_card (ho : Odd h) :
    (endpointExtra h).card = if 3 ∣ h then orbitCount (7*(h/3)) (2*(h/3)) else 0 := by
  classical
  have hp := ho.pos
  unfold endpointExtra
  split
  next hd => exact deletion_classes (by omega) (endpoint_order ho hd) (by omega)
  next => exact card_empty

theorem count_endpoint (hn : threshold ≤ 4*h+1) (ho : Odd h) :
    (shapes (4*h+1) (7*h)).Finite ∧ (shapes (4*h+1) (7*h)).ncard = endpointCount h := by
  classical
  obtain ⟨x, hx⟩ := root_exists (by decide : 0 < 2) I_ne_zero
  have he : Eighth x := Or.inl hx
  have hh : 3 ≤ h := by have := threshold_ge; omega
  have hm : affineClass (four h x) ∉
      insert (affineClass (four h (-x))) (endpointExtra h) := by
    rw [mem_insert, not_or]
    exact ⟨two_classes hh ho hx, not_extra hh ho he⟩
  rw [endpoint_shapes hn ho hx, Set.ncard_coe_finset, card_insert_of_notMem hm,
    card_insert_of_notMem (not_extra hh ho he.neg), endpointExtra_card ho, endpointCount]
  exact ⟨finite_toSet _, by omega⟩

end Directions
