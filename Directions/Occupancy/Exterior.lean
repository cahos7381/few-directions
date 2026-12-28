module

public import Directions.Occupancy.Filling
public import Directions.Occupancy.GeometricIff
public import Directions.Occupancy.Boundary

/-!
# Noncentral exceptions in the last four directions force central symmetry
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {Q : Finset ℂ} {p x : ℂ} {h : ℕ}

theorem Outlying.forces_opposite (ho : Outlying Q p h) (hg : General Q)
    (hm : (lines Q).card + 5 ≤ 2*Q.card) : -p ∈ Q ∧ 0 ∉ Q := by
  rw [card_lines] at hm
  suffices ht : -p ∈ Q from ⟨ht, Filling.no_centre hg ho.mem ht ho.nz⟩
  by_contra hn
  have hs : onCircle Q ⊆ Q := filter_subset ..
  have hc := card_sdiff_add_card_eq_card hs
  have he : Q \ onCircle Q ⊆ {0,p} := by
    intro q hq
    rcases mem_insert.mp (ho.other hq) with h | h
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr
      ((mem_insert.mp h).resolve_right fun he => hn (mem_singleton.mp he ▸ (mem_sdiff.mp hq).1))))
  have hb := (card_le_card he).trans card_le_two
  by_cases hz : 0 ∈ Q
  · have hi := insert_subset hz hs
    have hu := onCircle_unit Q
    have := (ho.regular.large ho.pos ((hg.mono hi).antipodeFree hu) hu).trans
      (card_le_card (codes_mono hi))
    omega
  have he' : Q \ onCircle Q ⊆ {p} := by
    intro q hq
    exact (mem_insert.mp (he hq)).resolve_left (fun h => hz (h ▸ (mem_sdiff.mp hq).1))
  have := one_layer_external hg hs ho.mem ho.off ho.pos ho.regular
  have h1 := card_le_card he'
  rw [card_singleton] at h1
  omega

theorem Outlying.symmetric (ho : Outlying Q p h) (hg : General Q)
    (hn : 58 ≤ Q.card) (hm : (lines Q).card + 5 ≤ 2*Q.card) :
    Even h ∧ 0 ∉ Q ∧ ∀ x ∈ Q, -x ∈ Q := by
  obtain ⟨hp,hz⟩ := ho.forces_opposite hg hm
  have hs : onCircle Q ⊆ Q := filter_subset ..
  have := ho.size_nonzero hz
  rw [card_lines] at hm
  have he : Even h := by
    by_contra hne
    have := Filling.odd_bound hg ho.mem hp ho.nz ho.off hs
      (Nat.not_even_iff_odd.mp hne) ho.regular ho.size (by omega)
    omega
  refine ⟨he,hz,fun t ht => ?_⟩
  by_cases hc : t ∈ onCircle Q
  · by_contra hh
    have := Filling.asym_bound hg ho.mem hp ho.nz ho.off hs ho.pos he ho.regular
      ⟨t,hc,fun he' => hh (hs he')⟩
    omega
  have h' := ho.other (mem_sdiff.mpr ⟨ht,hc⟩)
  simp only [mem_insert,mem_singleton] at h'
  rcases h' with rfl | rfl | rfl
  · exact (hz ht).elim
  · exact hp
  · rw [neg_neg]; exact ho.mem

theorem no_unique_symmetric (hg : General Q) (hi : SingleInterior Q x)
    (hz : 0 ∉ Q) (hs : ∀ x ∈ Q, -x ∈ Q) : False := by
  let F := multiplyBy (-1) (by norm_num)
  have he : Q.image F = Q := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun x hx => by simpa [F] using hs _ hx
    rw [card_image_of_injective _ F.injective]
  have hi' := hi.image_affine F
  rw [he,show F x = -x by simp [F]] at hi'
  have hh := ((single_iff_unique hg).mp hi).2.2 _ hi'.1 hi'.2.1
  exact hz (neg_eq_self.mp hh ▸ hi.1)

theorem Outlying.single_lower (ho : Outlying Q p h) (hg : General Q)
    (hi : SingleInterior Q x) (hn : 58 ≤ Q.card) :
    2*Q.card ≤ (lines Q).card + 4 := by
  by_contra! hm
  obtain ⟨_,hz,hs⟩ := ho.symmetric hg hn (by omega)
  exact no_unique_symmetric hg hi hz hs

end Directions
