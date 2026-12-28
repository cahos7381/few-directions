module

public import Directions.Occupancy.Apex

/-!
# Exact direction count for the one-pole configurations

The pole shares the two tangent directions with the base. When j is
even it also shares the direction through 1 and the deleted vertex
−1. The tangent bound proves that there are no other savings.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {A : Finset ℂ} {j : ℕ} {x p : ℂ}

theorem OneLayer.of_dense (hj : 0 < j) (hs : A ⊆ roots j) (hd : j+2 < 2*A.card) :
    OneLayer A j := by
  have hu : Phase.UnitSet A := fun _ hx => roots_unit hj (hs hx)
  obtain ⟨B,hB⟩ := exists_lift hu
  obtain ⟨H,hH⟩ := exists_lift (P := roots j) (fun _ h => roots_unit hj h)
  have hcg := card_coords H
  have hcb := card_coords B
  rw [hH,card_roots hj] at hcg
  rw [hB] at hcb
  have hsub : B ⊆ H := by
    intro b hb
    have he := mem_coords.mpr hb
    rw [hB] at he
    rw [← mem_coords,hH]
    exact hs he
  have hr := dense_one square_bound_units (Phase.group_roots hj hH) hsub (by omega)
  refine ⟨hs,hd,?_⟩
  rw [← hB,codes_units (by rw [hB]; exact hu),hr,hH,layer]
  simp only [neg_one_mul]

theorem Chord.Touch.fan_eq (h : Chord.Touch p x) (hx : ‖x‖ = 1) (hp : ‖p‖ ≠ 1) :
    fan p x = -(x*x) := by
  have hne : x ≠ p := fun e => hp (e ▸ hx)
  rw [fan,code,div_eq_iff (show conj (x-p) ≠ 0 by simpa only [map_ne_zero] using sub_ne_zero.mpr hne),map_sub]
  unfold Chord.Touch at h
  linear_combination -h + x * unit_conj hx

namespace Apex

open Chord

theorem base_regular (hj : 8 < j) : OneLayer (base j) j := by
  apply OneLayer.of_dense (A := base j) (by omega) (erase_subset ..)
  rw [base_card (by omega)]
  split <;> omega

theorem overlap_size (hj : 8 < j) :
    j+2 ≤ (base j).card + (codes (base j) ∩ (base j).image (fan (point j))).card := by
  have h0 : 0 < j := by omega
  obtain ⟨t,ht,u,hu,hne,ht',hu'⟩ := contacts hj
  have hinc (x) (hx : x ∈ base j) (hc : Touch (point j) x) :
      fan (point j) x ∈ codes (base j) := by
    have h := (mem_erase.mp hx).2
    rw [(base_regular hj).dirs,hc.fan_eq (base_unit h0 _ hx) (outside hj).ne']
    exact mem_image.mpr ⟨_,mul_mem_roots h0 h h,neg_one_mul _⟩
  have hi := (general hj).fan_injective (mem_insert_self (point j) (base j))
    (subset_insert ..) (off_base hj)
  have bound (B : Finset ℂ) (hb : B ⊆ base j)
      (hm : ∀ x ∈ B, fan (point j) x ∈ codes (base j)) :
      B.card ≤ (codes (base j) ∩ (base j).image (fan (point j))).card := by
    have := card_le_card (subset_inter (image_subset_iff.mpr hm) (image_mono _ hb))
    rwa [card_image_of_injOn (hi.mono (coe_subset.mpr hb))] at this
  have hs : ({t,u} : Finset ℂ) ⊆ base j := insert_subset ht (singleton_subset_iff.mpr hu)
  have hm : ∀ x ∈ ({t,u} : Finset ℂ), fan (point j) x ∈ codes (base j) := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact hinc _ ht ht'
    rw [mem_singleton.mp hx]
    exact hinc _ hu hu'
  rw [base_card h0]
  by_cases he : Even j
  · have h1 : fan (point j) 1 ∈ codes (base j) := by
      rw [axis_fan norm_one (outside hj).ne' (by simp [point_conj]),one_pow,(base_regular hj).dirs]
      exact mem_image.mpr ⟨-1,(mem_roots h0).mpr he.neg_one_pow,neg_one_mul _ |>.trans (neg_neg _)⟩
    have hnot : ¬Touch (point j) 1 := by
      rw [contact norm_one,proj,one_re,div_eq_iff (height_bounds hj).1.ne',one_mul]
      exact (height_bounds hj).2.1.ne'
    have hn : (1 : ℂ) ∉ ({t,u} : Finset ℂ) := by
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun e => hnot (e.symm ▸ ht'),fun e => hnot (e.symm ▸ hu')⟩
    have h := bound _ (insert_subset (one_base h0) hs) (by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx'
      · exact h1
      exact hm _ hx')
    rw [card_insert_of_notMem hn,card_pair hne] at h
    rw [ite_eq_left he]
    omega
  have h := bound _ hs hm
  rw [card_pair hne] at h
  rw [ite_eq_right he]
  omega

theorem count (hj : 8 < j) : (lines (config j)).card+4 = 2*(config j).card := by
  have hn : 0 < j := by omega
  have hs := base_regular hj
  have hl := one_layer_external (general hj) (subset_insert ..) (mem_insert_self ..)
    (outside hj).ne' hn hs
  have hu := overlap_size hj
  have he := card_union_add_card_inter (codes (base j)) ((base j).image (fan (point j)))
  have hb : ((base j).image (fan (point j))).card ≤ (base j).card := card_image_le
  rw [hs.card hn,← codes_insert (off_base hj)] at he
  rw [card_lines,config,card_insert_of_notMem (off_base hj)]
  unfold config at hl
  omega

end Apex

end Directions
