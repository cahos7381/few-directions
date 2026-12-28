module

public import Directions.Occupancy.FourPhases
public import Directions.Occupancy.TwoRecurrences

/-!
# From a subgroup atom to a small set of phases

For a finite subgroup H of order h in the nonzero complex numbers, powers
z ↦ z^h separate the H-cosets. These lemmas count the fibres, bound the
number of holes and exclude antipodal phases when the fibres are dense.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Pointwise

namespace Phase

variable {A B H : Finset ℂˣ} {u v : ℂˣ} {h : ℕ}

def power (h : ℕ) : ℂˣ →* ℂ where
  toFun z := (z:ℂ)^h
  map_one' := by simp
  map_mul' x y := by rw [Units.val_mul, mul_pow]

def phases (h : ℕ) (A : Finset ℂˣ) : Finset ℂ := A.image (power h)

def fibre (A H : Finset ℂˣ) (u : ℂˣ) := A ∩ translate u H

theorem power_ne (u : ℂˣ) (h : ℕ) : power h u ≠ 0 := pow_ne_zero _ u.ne_zero

theorem power_eq (hh : IsFiniteSubgroup H) :
    power H.card u = power H.card v ↔ u ∈ translate v H := by
  rw [← mem_coords, hh.coords_translate, mem_layer (card_pos.mpr hh.nonempty) v.ne_zero]
  rfl

theorem power_neg (ho : Odd h) (u : ℂˣ) : power h (-u) = -power h u :=
  ho.neg_pow (u : ℂ)

theorem power_eq_of_fibre (hh : IsFiniteSubgroup H) (hx : u ∈ fibre A H v) :
    power H.card u = power H.card v := (power_eq hh).mpr (mem_inter.mp hx).2

theorem phases_mul (h : ℕ) (A B : Finset ℂˣ) :
    phases h (A*B) = phases h A * phases h B := image_mul (power h)

theorem phases_card (hh : IsFiniteSubgroup H) (A : Finset ℂˣ) :
    (A*H).card = (phases H.card A).card * H.card := by
  have hm : Set.MapsTo (power H.card) (↑(A*H) : Set ℂˣ) ↑(phases H.card A) := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hz
    exact mem_image.mpr ⟨x, hx, ((power_eq hh).mpr (mem_translate hy)).symm⟩
  rw [card_eq_sum_card_fiberwise hm]
  refine Eq.trans (sum_congr rfl (g := fun _ => H.card) ?_) ?_
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have he : ((A * H).filter fun u => power H.card u = power H.card x) = translate x H := by
      ext u
      rw [mem_filter, power_eq hh]
      exact and_iff_right_of_imp (fun ht => translate_subset_mul hx ht)
    rw [he, card_translate]
  · simp

theorem fibre_min (hh : IsFiniteSubgroup H) (hu : u ∈ A) :
    A.card + H.card ≤ (fibre A H u).card + (A*H).card := by
  have hle := card_le_card (union_subset (subset_mul_left A hh.one_mem) (translate_subset_mul hu))
  have ht := card_inter_add_card_union A (translate u H)
  rw [card_translate] at ht
  unfold fibre
  omega

theorem sum_fibres (hh : IsFiniteSubgroup H) (hu : u ∈ A) (hv : v ∈ A)
    (hne : power H.card u ≠ power H.card v) (hcard : (A*H).card = 2*H.card) :
    (fibre A H u).card + (fibre A H v).card = A.card := by
  have hd := hh.disjoint_of_ne (show translate u H ≠ translate v H by
    intro he
    exact hne ((power_eq hh).mpr (he ▸ self_mem_translate hh.one_mem)))
  have hs := union_subset (translate_subset_mul hu) (translate_subset_mul (B := H) hv)
  have he : translate u H ∪ translate v H = A * H := by
    refine eq_of_subset_of_card_le hs ?_
    rw [card_union_of_disjoint hd, card_translate, card_translate, hcard, two_mul]
  unfold fibre
  rw [← card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left, he, inter_eq_left.mpr (subset_mul_left A hh.one_mem)]

theorem separated (hh : IsFiniteSubgroup H) (ha : AntipodeFree (coords A))
    (hl : H.card < (fibre A H u).card + (fibre A H v).card) :
    power H.card u ≠ power H.card (-v) := by
  intro he
  have hd : Disjoint (fibre A H u) ((fibre A H v).image (-·)) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz'
    exact ha x (mem_coords.mpr (mem_inter.mp hx).1)
      ((mem_coords (u := -x)).mpr (mem_inter.mp hz).1)
  have hs : fibre A H u ∪ (fibre A H v).image (-·) ⊆ translate u H := by
    refine union_subset inter_subset_right (image_subset_iff.mpr fun x hx => ?_)
    rw [← power_eq hh, he]
    have hx' := power_eq_of_fibre hh hx
    rw [← neg_one_mul, ← neg_one_mul v, map_mul, map_mul, hx']
  have := card_le_card hs
  rw [card_union_of_disjoint hd, card_image_of_injective _ neg_injective, card_translate] at this
  omega

theorem odd (hh : IsFiniteSubgroup H) (ha : AntipodeFree (coords A))
    (hl : H.card < 2 * (fibre A H u).card) : Odd H.card := by
  apply Nat.not_even_iff_odd.mp
  intro he
  exact separated (u := u) (v := u) hh ha (by omega) (he.neg_pow (u:ℂ)).symm

def Thick (A H : Finset ℂˣ) : Prop := 2*(A*H).card + 2 < 2*A.card + H.card

theorem Thick.large (hd : Thick A H) (hh : IsFiniteSubgroup H) (hu : u ∈ A) :
    H.card + 2 < 2 * (fibre A H u).card := by
  have := fibre_min hh hu
  unfold Thick at hd
  omega

theorem Thick.free (hd : Thick A H) (hh : IsFiniteSubgroup H) (ha : AntipodeFree (coords A)) :
    AntipodeFree (phases H.card A) := by
  intro z hz hz'
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
  obtain ⟨v, hv, he⟩ := mem_image.mp hz'
  have h1 := hd.large hh hu
  have h2 := hd.large hh hv
  have ho := odd (u := u) hh ha (by omega)
  exact separated (u := v) (v := u) hh ha (by omega) (he.trans (power_neg ho _).symm)

theorem filled (hh : IsFiniteSubgroup H)
    (hl : H.card + 2 < (fibre A H u).card + (fibre A H v).card) :
    translate (u*v) H ⊆ restricted A :=
  dense_pair square_bound_units hh inter_subset_right inter_subset_right
    inter_subset_left inter_subset_left hl

theorem Thick.saturated (hd : Thick A H) (hh : IsFiniteSubgroup H) :
    A*A*H = A*A := by
  refine Subset.antisymm ?_ (subset_mul_left _ hh.one_mem)
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hz
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hx
  have h1 := hd.large hh hu
  have h2 := hd.large hh hv
  exact restricted_subset A (filled (u := u) (v := v) hh (by omega) (mem_translate hy))

theorem Thick.prod_card (hd : Thick A H) (hh : IsFiniteSubgroup H) :
    (A*A).card = (phases H.card A * phases H.card A).card * H.card := by
  have he := phases_card hh (A*A)
  rwa [hd.saturated hh, phases_mul] at he

def width (A : Finset ℂˣ) := (codes (insert 0 (coords A))).card

theorem charge (ha : AntipodeFree (coords A)) (hu : ∀ x ∈ coords A, ‖x‖ = 1)
    (hs : B ⊆ restricted A) (hd : ∀ x ∈ fibre A H u, -(x*x) ∉ B) :
    B.card + (fibre A H u).card ≤ width A := by
  let C := (coords B).image (-·)
  let D := (coords (fibre A H u)).image (· ^ 2)
  have ht : coords (fibre A H u) ⊆ coords A := coords_mono inter_subset_left
  have hdis : Disjoint C D := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hz'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    obtain ⟨w, hw, he⟩ := mem_image.mp hz
    apply hd x hx
    rw [← mem_coords, Units.val_neg, Units.val_mul, ← pow_two, ← he, neg_neg]
    exact hw
  have hsub : C ∪ D ⊆ codes (insert 0 (coords A)) := by
    rw [codes_centre hu, codes_units hu]
    exact union_subset_union (image_mono _ (coords_mono hs)) (image_mono _ ht)
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hle
  unfold C D at hle
  rwa [card_image_of_injective _ neg_injective, ha.squares_card ht, card_coords, card_coords] at hle

theorem charge_pair (hh : IsFiniteSubgroup H)
    (ha : AntipodeFree (coords A)) (hu : ∀ x ∈ coords A, ‖x‖ = 1)
    (hne : power H.card u ≠ power H.card v)
    (hl : H.card + 2 < (fibre A H u).card + (fibre A H v).card)
    (hm : (fibre A H v).card ≤ (fibre A H u).card) :
    2 * H.card + (fibre A H u).card ≤ width A := by
  have hs : translate (u*u) H ∪ translate (u*v) H ⊆ restricted A :=
    union_subset (filled hh (by omega)) (filled hh hl)
  have hd := hh.disjoint_of_ne (show translate (u*u) H ≠ translate (u*v) H by
    intro he
    have hmem : u*u ∈ translate (u*v) H := he ▸ self_mem_translate hh.one_mem
    rw [← power_eq hh, map_mul, map_mul] at hmem
    exact hne (mul_left_cancel₀ (power_ne _ _) hmem))
  have ho := odd (u := u) hh ha (by omega)
  have hle := charge (u := u) (H := H) ha hu hs (by
    intro x hx hx'
    have he := power_eq_of_fibre hh hx
    rw [mem_union, ← power_eq hh, ← power_eq hh, power_neg ho, map_mul, map_mul, map_mul,
      he, ← mul_neg] at hx'
    rcases hx' with h | h
    · exact power_ne _ _ (neg_eq_self.mp (mul_left_cancel₀ (power_ne _ _) h))
    · exact separated (u := v) (v := u) hh ha (by omega)
        (by rw [power_neg ho]; exact (mul_left_cancel₀ (power_ne _ _) h).symm))
  rw [card_union_of_disjoint hd, card_translate, card_translate, ← two_mul] at hle
  exact hle

theorem cover_of_budget (hh : IsFiniteSubgroup H) (ha : AntipodeFree (coords A))
    (hu : ∀ x ∈ coords A, ‖x‖ = 1)
    (ho : Odd H.card) (hl : width A + (A*H).card < (restricted A).card + A.card + H.card) :
    Covered (phases H.card A) := by
  intro z hz
  obtain ⟨u, hx, rfl⟩ := mem_image.mp hz
  by_contra hn
  have hb := charge (u := u) (H := H) ha hu (Subset.refl (restricted A)) (by
    intro t ht he
    apply hn
    rw [← phases_mul, ← power_eq_of_fibre hh ht, pow_two, ← map_mul, ← power_neg ho]
    exact mem_image_of_mem _ (restricted_subset _ he))
  have := fibre_min hh hx
  omega

end Phase

end Directions
