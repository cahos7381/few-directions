module

public import Directions.Occupancy.Fibres

/-!
# Inverse theorem at the seven-quarters threshold

Using the multiplicative embedding into a field gives the needed moment
bound for A of size at least 17. The argument here allows the endpoint.
The only alternative to the two-polygon model will occur at equality.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Pointwise

namespace Phase

variable {A H : Finset ℂˣ} {u v : ℂˣ}

structure Window (A : Finset ℂˣ) : Prop where
  unit : ∀ x ∈ coords A, ‖x‖ = 1
  free : AntipodeFree (coords A)
  one : 1 ∈ A
  size : 17 ≤ A.card
  bound : 4 * width A ≤ 7 * A.card

structure Packet (A H : Finset ℂˣ) : Prop where
  group : IsFiniteSubgroup H
  lower : 2 * H.card ≤ (A*H).card
  upper : 4 * (A*H).card ≤ 4 * H.card + 3 * A.card
  expands : A*A*H = A*A → 2 * (A*H).card ≤ (A*A).card + H.card

theorem Window.mono (h : Window A) : (restricted A).card ≤ width A := by
  have he := card_le_card (codes_mono (subset_insert 0 (coords A)))
  rwa [card_codes_units h.unit] at he

theorem Window.full (h : Window A) : A*A = restricted A := by
  refine Subset.antisymm ?_ (restricted_subset A)
  intro d hd
  by_contra hn
  have hmiss : d ∈ missing A := mem_sdiff.mpr ⟨hd,hn⟩
  obtain ⟨x, hx, rfl⟩ := exists_square_of_missing hmiss
  have hn' := h.size
  have hl := Moments.unique_bound (A := A) (B := A) (R := restricted A)
    (f := Units.coeHom ℂ) Units.val_injective (fun _ h₁ _ h₂ => mul_mem_restricted h₁ h₂)
    (by omega) hx hx (by
      intro a ha b hb he
      have hab := eq_of_missing ha hb (show a*b ∈ missing A by rwa [he])
      have he' : (a:ℂ)^2 = (x:ℂ)^2 := by
        rw [← hab] at he
        rw [pow_two, pow_two]
        exact congrArg Units.val he
      have hh := (sq_eq_sq_iff_eq_or_eq_neg.mp he').resolve_right (fun hn =>
        h.free _ (mem_coords.mpr hx) (hn ▸ mem_coords.mpr ha))
      exact ⟨Units.ext hh, hab.symm.trans (Units.ext hh)⟩)
  have := h.bound
  have := h.mono
  omega

theorem Window.gap (h : Window A) : ∃ u ∈ Subgroup.closure (A : Set ℂˣ), u ∉ A*A := by
  let U := Subgroup.closure (A : Set ℂˣ)
  have ha : ∀ a ∈ A, a ∈ U := fun _ hx => Subgroup.subset_closure hx
  by_contra! hn
  have hs := Atom.prod_sub ha ha
  have hh : IsFiniteSubgroup (A*A) := ⟨hn _ U.one_mem,
    fun {_ _} hx hy => hn _ (U.mul_mem (hs _ hx) (hs _ hy)),
    fun {_} hx => hn _ (U.inv_mem (hs _ hx))⟩
  have hle := h.mono
  rw [← h.full] at hle
  have := h.bound
  have := h.size
  have h1 : OneLayer (coords A) (A*A).card := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hh.coords_eq_roots]
      exact coords_mono (subset_mul_left A h.one)
    · rw [card_coords]
      omega
    · rw [codes_units h.unit, ← h.full, hh.coords_eq_roots, neg_roots]
  have h2 := h1.large (card_pos.mpr hh.nonempty) h.free h.unit
  rw [card_coords] at h2
  unfold width at *
  omega

theorem Window.packet (h : Window A) : ∃ H, Packet A H := by
  let U := Subgroup.closure (A : Set ℂˣ)
  have ha : ∀ a ∈ A, a ∈ U := fun _ hx => Subgroup.subset_closure hx
  obtain ⟨H, hh, hm⟩ := Atom.subgroup_atom h.one ha h.gap
  have hsub : ¬A ⊆ H := by
    intro hs
    have hu : U ≤ hh.subgroup := (Subgroup.closure_le _).mpr hs
    obtain ⟨x, hx, hn⟩ := hm.gap
    exact hn (subset_mul_right _ h.one (hu hx))
  obtain ⟨g, hg, hgn⟩ := not_subset.mp hsub
  refine ⟨H, hh, ?_, ?_, ?_⟩
  · have hc := card_le_card (union_subset (subset_mul_right H h.one) (translate_subset_mul hg))
    rwa [hh.card_two_cosets hgn] at hc
  · have hl := hm.least A ⟨⟨1, h.one⟩, ha, h.gap⟩
    rw [h.full] at hl
    have := h.bound
    have := h.mono
    omega
  · intro he
    have hd : A*(A*H) = A*A := (mul_assoc ..).symm.trans he
    have hh' := hm.least (A*H) ⟨⟨_, mul_mem_mul h.one hh.one_mem⟩, Atom.prod_sub ha hm.sub,
      by rw [hd]; exact h.gap⟩
    rwa [hd, ← two_mul] at hh'

theorem Packet.count (hp : Packet A H) :
    2 ≤ (phases H.card A).card ∧ (phases H.card A).card ≤ 4 := by
  have hl := hp.lower
  have hu := hp.upper
  have hs := card_le_card (subset_mul_left A hp.group.one_mem)
  have hh := card_pos.mpr hp.group.nonempty
  constructor
  · rw [phases_card hp.group] at hl
    exact Nat.le_of_mul_le_mul_right hl hh
  · apply Nat.le_of_mul_le_mul_right _ hh
    rw [← phases_card hp.group]
    omega

theorem Packet.two (hp : Packet A H) (hl : (A*H).card < 3*H.card) :
    (A*H).card = 2*H.card := by
  have ha := hp.count.1
  have hh := card_pos.mpr hp.group.nonempty
  rw [phases_card hp.group] at hl ⊢
  have hb := Nat.lt_of_mul_lt_mul_right hl
  rw [show (phases H.card A).card = 2 by omega]

theorem Packet.two_points (hp : Packet A H) (h : Window A)
    (hl : (A*H).card = 2*H.card) : ∃ v ∈ A, v ∉ H ∧ A ⊆ H ∪ translate v H := by
  have hh := card_pos.mpr hp.group.nonempty
  have hsub : ¬A ⊆ H := by
    intro he
    have := card_le_card (hp.group.translates_subset he)
    omega
  obtain ⟨v, hv, hn⟩ := not_subset.mp hsub
  refine ⟨v, hv, hn, fun x hx => ?_⟩
  by_contra hb
  have := hp.group.large_of_three h.one hv hn hx hb
  omega

theorem Packet.thick (hp : Packet A H) (h : Window A) : Thick A H := by
  have hn := h.size
  have hb := h.bound
  have hu := hp.upper
  have hh := hp.group
  unfold Thick
  by_cases hl : (A*H).card < 3*H.card
  · have ht := hp.two hl
    obtain ⟨v, hv, hvn, _⟩ := hp.two_points h ht
    have he : power H.card v ≠ power H.card 1 := by
      rw [map_one]
      exact hh.pow_ne_one hvn
    have hf := sum_fibres hh hv h.one he ht
    rcases le_total (fibre A H 1).card (fibre A H v).card with hs | hs
    · have := charge_pair hh h.free h.unit he (by omega) hs
      omega
    · have := charge_pair hh h.free h.unit he.symm (by omega) hs
      omega
  omega

theorem Packet.covered (hp : Packet A H) (h : Window A) : Covered (phases H.card A) := by
  have hh := hp.group
  have hd := hp.thick h
  have ht := hd.large hh h.one
  have ho := odd (u := 1) hh h.free (by omega)
  have hs := hp.expands (hd.saturated hh)
  rw [h.full] at hs
  have hle := card_le_card (subset_mul_left A hh.one_mem)
  have := h.bound
  have := h.size
  exact cover_of_budget hh h.free h.unit ho (by omega)

theorem Packet.small (hp : Packet A H) (h : Window A) :
    (phases H.card A * phases H.card A).card < 2 * (phases H.card A).card := by
  have hd := hp.thick h
  have hcard := card_le_card (subset_mul_left A hp.group.one_mem)
  have := h.bound
  have := h.size
  have hl := h.mono
  rw [← h.full] at hl
  apply Nat.lt_of_mul_lt_mul_right (a := H.card)
  rw [← hd.prod_card hp.group, mul_assoc, ← phases_card hp.group]
  omega

theorem Packet.double (hp : Packet A H) (h : Window A)
    (hc : (phases H.card A).card = 2) : ∃ g, TwoLayers (coords A) H.card g := by
  have hh := hp.group
  have hl := phases_card hh A
  rw [hc] at hl
  obtain ⟨u, hu, hn, hs⟩ := hp.two_points h hl
  have hd := hp.thick h
  have ho := hd.free hh h.free
  have hsq : u*u ∉ H := by
    intro he
    have h1 : (1 : ℂ) ∈ phases H.card A := by
      simpa using (show power H.card 1 ∈ phases H.card A from mem_image_of_mem _ h.one)
    have h2 : power H.card u ∈ phases H.card A := mem_image_of_mem _ hu
    have h3 : power H.card (u*u) = power H.card 1 :=
      (power_eq hh).mpr (by rwa [translate_one])
    rw [map_mul, map_one, ← pow_two, sq_eq_one_iff] at h3
    exact h3.elim (hh.pow_ne_one hn) (fun he' => ho _ h1 (he' ▸ h2))
  have hsize : 3*H.card + 2 < 2*A.card := by unfold Thick at hd; omega
  have he := dense_two square_bound_units hh hs hsize
  refine ⟨↑u, mem_coords.mpr hu, hh.pow_ne_one hn, ?_, ?_, by rwa [card_coords], ?_, ?_⟩
  · have := hh.pow_ne_one hsq
    rwa [Units.val_mul, mul_pow, ← pow_two] at this
  · have := coords_mono hs
    rwa [coords_union, hh.coords_eq_roots, hh.coords_translate] at this
  · rw [codes_units h.unit, he, coords_union, coords_union, hh.coords_eq_roots,
      hh.coords_translate, hh.coords_translate, image_union, image_union, neg_roots,
      neg_layer, neg_layer, Units.val_mul, ← pow_two]
  · rw [card_codes_units h.unit, he, hh.card_three_cosets hn hsq]

theorem Packet.quad (hp : Packet A H) (h : Window A) (hl : 3 ≤ (phases H.card A).card) :
    Odd H.card ∧ A.card = 4*H.card ∧ width A = 7*H.card ∧ A*H = A ∧
      ∃ u ∈ A, ∃ x : ℂ, (x^2 = I ∨ x^2 = -I) ∧
        scale (power H.card u)⁻¹ (phases H.card A) = quartet x := by
  have hh := hp.group
  have hd := hp.thick h
  have ht := hd.large hh h.one
  have ho := odd (u := 1) hh h.free (by omega)
  obtain ⟨hc, he, z, hz, hx⟩ :=
    three_or_four (hd.free hh h.free) (hp.covered h) hl hp.count.2 (hp.small h)
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
  have h1 := phases_card hh A
  have h2 := hd.prod_card hh
  rw [hc] at h1
  rw [he, h.full] at h2
  have hs := subset_mul_left A hh.one_mem
  have := card_le_card hs
  have := h.mono
  have := h.bound
  exact ⟨ho, by omega, by omega, (eq_of_subset_of_card_le hs (by omega)).symm, u, hu, hx⟩

theorem all_fibres (hh : IsFiniteSubgroup H) (he : A*H = A) (z : ℂ) :
    z ∈ coords A ↔ z^H.card ∈ phases H.card A := by
  constructor
  · intro hz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ hu
  intro hz
  obtain ⟨u, hu, heq⟩ := mem_image.mp hz
  have hz0 : z ≠ 0 := by
    intro h
    exact power_ne u _ (heq.trans (by rw [h, zero_pow (card_pos.mpr hh.nonempty).ne']))
  let v := Units.mk0 z hz0
  have hv : v ∈ translate u H := (power_eq hh).mp heq.symm
  have hs : v ∈ A*H := translate_subset_mul hu hv
  rw [he] at hs
  exact mem_coords.mpr hs

end Phase

end Directions
