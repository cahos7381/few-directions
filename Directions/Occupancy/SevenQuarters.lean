module

public import Directions.Occupancy.Window
public import Directions.Occupancy.NearTwo

/-!
# Classification up to and including seven quarters of the circle size

There is a new family at equality. At this stage its statement describes
the normalized point set by an equation; the construction is separate.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

/-- A complete set of four regular polygons with the centre. -/
structure InFour (P : Finset ℂ) (p : ℂ) (h : ℕ) : Prop where
  odd : Odd h
  centre : p ∈ P
  size : P.card = 4*h + 1
  directions : (lines P).card = 7*h
  embedding : ∃ (F : PlaneMap) (x : ℂ), F p = 0 ∧ (x^2 = I ∨ x^2 = -I) ∧
    ∀ z, z ∈ P.image F ↔ z = 0 ∨ z^h ∈ Phase.quartet x

variable {A H : Finset ℂˣ} {P : Finset ℂ} {p : ℂ} {h : ℕ}

theorem InFour.of_affine {F : PlaneMap} (hm : InFour (P.image F) (F p) h) : InFour P p h := by
  obtain ⟨G, x, hg, hx, hq⟩ := hm.embedding
  have hp : p ∈ P := by
    obtain ⟨z, hz, he⟩ := mem_image.mp hm.centre
    exact F.injective he ▸ hz
  refine ⟨hm.odd, hp, by rw [← hm.size, card_image_of_injective _ F.injective],
    by rw [← card_lines_affine F, hm.directions], F.trans G, x, hg, hx, ?_⟩
  rw [image_image] at hq
  exact hq

namespace Phase

theorem Packet.inFour (hp : Packet A H) (h : Window A) (hl : 3 ≤ (phases H.card A).card) :
    InFour (insert 0 (coords A)) 0 H.card := by
  obtain ⟨ho, hc, he, hs, u, hu, x, hx, hq⟩ := hp.quad h hl
  have hn : (0:ℂ) ∉ coords A := fun hz => unit_ne (h.unit _ hz) rfl
  let F := multiplyBy (u:ℂ)⁻¹ (inv_ne_zero u.ne_zero)
  refine ⟨ho, mem_insert_self .., by rw [card_insert_of_notMem hn, card_coords, hc],
    by rw [card_lines]; exact he, F, x, by simp [F], hx, ?_⟩
  intro z
  rw [image_insert, mem_insert, show F 0 = 0 by simp [F], ← hq]
  apply or_congr_right
  constructor
  · intro hz
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
    rw [all_fibres hp.group hs] at ht
    change ((u:ℂ)⁻¹ * t)^H.card ∈ _
    rw [mul_pow, inv_pow]
    exact mem_image_of_mem ((power H.card u)⁻¹ * ·) ht
  · intro hz
    have ht : ((u:ℂ)*z)^H.card ∈ phases H.card A := by
      obtain ⟨t, ht, he⟩ := mem_image.mp hz
      rw [mul_pow, ← he]
      change power H.card u * _ ∈ _
      rwa [mul_inv_cancel_left₀ (power_ne _ _)]
    exact mem_image.mpr ⟨_, (all_fibres hp.group hs _).mpr ht,
      inv_mul_cancel_left₀ (u.ne_zero) _⟩

theorem Packet.inModel (hp : Packet A H) (h : Window A)
    (hc : (phases H.card A).card = 2) : InModel (insert 0 (coords A)) 0 H.card := by
  obtain ⟨g, hg⟩ := hp.double h hc
  have h0 := card_pos.mpr hp.group.nonempty
  have hn := unit_ne (h.unit _ hg.mem)
  have ho := hg.odd h0 hn h.free
  have he := hg.phase h0 h.free h.unit (by
    have := h.bound
    have := h.size
    rw [card_coords]
    unfold width at *
    omega)
  obtain ⟨c, hcu, hsub⟩ := hg.model_rotation ho hn he
  let G := multiplyBy _ (unit_ne hcu)
  refine ⟨ho, mem_insert_self .., by rw [card_lines, hg.card_centre ho h.unit he],
    G, by simp [G], ?_⟩
  rw [image_insert, show G 0 = 0 by simp [G]]
  exact insert_subset_insert _ (image_subset_iff.mpr hsub)

end Phase

theorem centred_seven_quarters (hg : General P) (hp : p ∈ P) (he : CentredEllipse P p)
    (hn : 18 ≤ P.card) (hm : 4*(lines P).card ≤ 7*(P.card-1)) :
    (∃ h, InModel P p h) ∨ (∃ h, InFour P p h) := by
  obtain ⟨F, B, hf, heq, hc, h1, hu⟩ := he.normal hp (by omega)
  obtain ⟨A, rfl⟩ := exists_lift hu
  have hg' := hg.image_affine F
  rw [heq] at hg'
  have hl := card_codes_affine F P
  rw [heq, ← card_lines P] at hl
  rw [card_coords] at hc
  have hw : Phase.Window A :=
    ⟨hu, hg'.antipodeFree hu, mem_coords.mp h1, by omega, by unfold Phase.width; omega⟩
  obtain ⟨H, hh⟩ := hw.packet
  rcases (show (Phase.phases H.card A).card = 2 ∨ 3 ≤ (Phase.phases H.card A).card by
    have := hh.count.1; omega) with h2 | h3
  · exact Or.inl ⟨_, InModel.of_affine (F := F) (by rw [hf, heq]; exact hh.inModel hw h2)⟩
  · exact Or.inr ⟨_, InFour.of_affine (F := F) (by rw [hf, heq]; exact hh.inFour hw h3)⟩

theorem centred_strict (hg : General P) (hp : p ∈ P) (he : CentredEllipse P p)
    (hn : 18 ≤ P.card) (hm : 4*(lines P).card < 7*(P.card-1)) :
    ∃ h, InModel P p h := by
  refine (centred_seven_quarters hg hp he hn hm.le).resolve_right ?_
  rintro ⟨h, hs⟩
  have := hs.size
  have := hs.directions
  omega

theorem centred_minimum_bound (hg : General P) (hp : p ∈ P) (he : CentredEllipse P p)
    (hn : 18 ≤ P.card) : 6*(P.card/4) + 3 ≤ (lines P).card := by
  by_contra! hl
  obtain ⟨h, hs⟩ := centred_strict hg hp he hn (by omega)
  have := hs.lower
  unfold orderFor at this
  omega

end Directions
