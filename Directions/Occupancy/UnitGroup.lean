module

public import Directions.Occupancy.Dense
public import Directions.Occupancy.Count

/-!
# Passing between the circle and a commutative group

The group is the group of nonzero complex numbers. Finiteness alone forces
each finite subgroup of order h to have precisely the h-th roots of unity
as its complex coordinates.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Pointwise

def coords (A : Finset ℂˣ) : Finset ℂ := A.image Units.val

variable {A H : Finset ℂˣ} {u v : ℂˣ} {P : Finset ℂ}

theorem mem_coords : (u : ℂ) ∈ coords A ↔ u ∈ A := by
  rw [coords, mem_image]
  exact ⟨fun ⟨v, hv, he⟩ => Units.ext he ▸ hv, fun h => ⟨_, h, rfl⟩⟩

@[simp] theorem card_coords (A : Finset ℂˣ) : (coords A).card = A.card :=
  card_image_of_injective _ Units.val_injective

theorem coords_mono (h : A ⊆ H) : coords A ⊆ coords H := image_mono _ h

theorem coords_union (A H : Finset ℂˣ) : coords (A ∪ H) = coords A ∪ coords H :=
  image_union ..

theorem exists_lift (hu : ∀ x ∈ P, ‖x‖ = 1) : ∃ A : Finset ℂˣ, coords A = P := by
  let f (x : ↥P) := Units.mk0 x.val (unit_ne (hu _ x.property))
  refine ⟨univ.image f, ?_⟩
  ext x
  rw [coords, image_image, mem_image]
  exact ⟨fun ⟨y, _, he⟩ => (show y.val = x from he) ▸ y.property,
    fun hx => ⟨⟨x, hx⟩, mem_univ _, rfl⟩⟩

theorem square_bound_units : SquareBound ℂˣ := by
  intro S d h
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp
  have hs : S ⊆ {u, -u} := by
    intro v hv
    have he : (v : ℂ) ^ 2 = (u : ℂ) ^ 2 := by
      rw [pow_two, pow_two]
      exact congrArg Units.val ((h v hv).trans (h u hu).symm)
    rw [mem_insert, mem_singleton]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).imp Units.ext (fun he' => Units.ext he')
  exact (card_le_card hs).trans card_le_two

theorem IsFiniteSubgroup.coords_eq_roots (h : IsFiniteSubgroup H) : coords H = roots H.card := by
  have h0 := card_pos.mpr h.nonempty
  refine eq_of_subset_of_card_le ?_ (by rw [card_coords, card_roots h0])
  intro x hx
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  let : Fintype ↥h.subgroup := inferInstanceAs (Fintype ↥H)
  let v : ↥h.subgroup := ⟨u, hu⟩
  have hp : v ^ H.card = 1 := by
    have hcard : Fintype.card ↥h.subgroup = H.card := Fintype.card_coe H
    rw [← hcard]
    exact pow_card_eq_one
  rw [mem_roots h0]
  exact congrArg (fun a : ↥h.subgroup => (a.val : ℂ)) hp

theorem IsFiniteSubgroup.coords_translate (h : IsFiniteSubgroup H) (g : ℂˣ) :
    coords (translate g H) = layer H.card g := by
  rw [layer, ← h.coords_eq_roots]
  simp only [coords, translate, image_image, Function.comp_def, Units.val_mul]

theorem IsFiniteSubgroup.pow_ne_one (h : IsFiniteSubgroup H) (hu : u ∉ H) :
    (u : ℂ) ^ H.card ≠ 1 := by
  intro he
  exact hu (mem_coords.mp (h.coords_eq_roots.symm ▸
    (mem_roots (card_pos.mpr h.nonempty)).mpr he))

theorem codes_units (hu : ∀ x ∈ coords A, ‖x‖ = 1) :
    codes (coords A) = (coords (restricted A)).image (-·) := by
  ext z
  rw [mem_codes, mem_image]
  constructor
  · rintro ⟨x, hx, y, hy, hn, rfl⟩
    rw [code_chord (hu x hx) (hu y hy) hn]
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact ⟨↑(u * v), mem_coords.mpr (mul_mem_restricted hu hv (fun he => hn (by rw [he]))), rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨u, hu', rfl⟩ := mem_image.mp hw
    obtain ⟨v, hv, t, ht, hne, rfl⟩ := mem_restricted.mp hu'
    have hx := mem_coords.mpr hv
    have hy := mem_coords.mpr ht
    have hn := Units.val_injective.ne hne
    exact ⟨_, hx, _, hy, hn, code_chord (hu _ hx) (hu _ hy) hn⟩

theorem card_codes_units (hu : ∀ x ∈ coords A, ‖x‖ = 1) :
    (codes (coords A)).card = (restricted A).card := by
  rw [codes_units hu, card_image_of_injective _ neg_injective, card_coords]

theorem neg_roots (h : ℕ) : (roots h).image (-·) = layer h (-1) := by simp [layer]

theorem neg_layer (h : ℕ) (c : ℂ) : (layer h c).image (-·) = layer h (-c) := by
  simp [layer, image_image, Function.comp_def]

end Directions
