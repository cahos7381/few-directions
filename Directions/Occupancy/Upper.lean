module

public import Directions.Occupancy.Counterexample

/-!
# Realizing 3h directions at every size from h + 2 to 2h + 1

The first regular polygon and the centre already realize two entire classes
of directions. Every single point of the second polygon realizes the third.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {h n : ℕ} {x : ℂ} {P : Finset ℂ}

theorem exists_sqrt_root (ho : Odd h) (hx : x ∈ roots h) :
    ∃ t ∈ roots h, t ^ 2 = x := by
  have h0 := ho.pos
  obtain ⟨k, rfl⟩ := ho
  have hx' := (mem_roots h0).mp hx
  refine ⟨x ^ (k + 1), (mem_roots h0).mpr ?_, ?_⟩
  · rw [← pow_mul, mul_comm (k + 1), pow_mul, hx', one_pow]
  · rw [← pow_mul, show (k + 1) * 2 = (2 * k + 1) + 1 by omega, pow_succ, hx', one_mul]

theorem root_directions (hh : 3 ≤ h) (ho : Odd h) (hs : roots h ⊆ P) (hp : 0 ∈ P) :
    roots h ∪ layer h (-1) ⊆ codes P := by
  intro d hd
  rcases mem_union.mp hd with hd | hd
  · obtain ⟨t, ht, he⟩ := exists_sqrt_root ho hd
    have hu := roots_unit ho.pos ht
    have hm := code_sub_mem (hs ht) hp (unit_ne hu)
    rwa [sub_zero, code_unit hu, he] at hm
  · obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
    obtain ⟨t, ht, u, hu, hn, rfl⟩ := exists_pair hh hw
    have hm := code_sub_mem (hs ht) (hs hu) hn
    rw [neg_one_mul]
    rwa [code_chord (roots_unit ho.pos ht) (roots_unit ho.pos hu) hn] at hm

theorem cross_directions (ho : Odd h) (hs : roots h ⊆ P) (hx : x ∈ layer h I) (hp : x ∈ P) :
    layer h (-I) ⊆ codes P := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  intro d hd
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
  have ht := mul_mem_roots ho.pos hw (inv_mem_roots ho.pos hv)
  have hn : I * v ≠ w * v⁻¹ := by
    intro he
    exact disjoint_left.mp (roots_disjoint_layer ho.pos I_ne_zero (rot_ne_one ho)) ht
      (mem_image.mpr ⟨v, hv, he⟩)
  have hv0 := unit_ne (roots_unit ho.pos hv)
  have hm := code_sub_mem hp (hs ht) hn
  rw [code_chord (by rw [norm_mul, norm_I, roots_unit ho.pos hv, mul_one])
    (roots_unit ho.pos ht) hn, mul_mul_mul_comm, mul_inv_cancel₀ hv0, mul_one, ← neg_mul] at hm
  exact hm

theorem codes_of_one_more (hh : 3 ≤ h) (ho : Odd h)
    (hs : insert 0 (roots h) ⊆ P) (hp : P ⊆ model h) (hc : h + 2 ≤ P.card) :
    codes P = palette h := by
  have h0 := ho.pos
  have hle : (insert 0 (roots h)).card < P.card := by
    rw [card_insert_of_notMem (fun h => unit_ne (roots_unit h0 h) rfl), card_roots h0]
    omega
  obtain ⟨v, hv, hn⟩ := exists_mem_notMem_of_card_lt_card hle
  have hv' : v ∈ layer h I := by
    have hm := hp hv
    simp only [model, rim, mem_insert, mem_union] at hm
    simp only [mem_insert, not_or] at hn
    exact (hm.resolve_left hn.1).resolve_left hn.2
  have ha := (subset_insert _ _).trans hs
  exact Subset.antisymm ((codes_mono hp).trans (codes_model_subset h0 ho))
    (union_subset (root_directions hh ho ha (hs (mem_insert_self ..)))
      (cross_directions ho ha hv' hv))

/-- The smallest positive odd h with n ≤ 2h + 1. -/
def orderFor (n : ℕ) : ℕ := 2 * (n / 4) + 1

theorem orderFor_odd (n : ℕ) : Odd (orderFor n) := ⟨_, rfl⟩

theorem orderFor_bounds (n : ℕ) :
    n ≤ 2 * orderFor n + 1 ∧ 2 * orderFor n + 1 ≤ n + 3 := by
  unfold orderFor
  omega

theorem orderFor_min (ho : Odd h) (hn : n ≤ 2 * h + 1) : orderFor n ≤ h := by
  obtain ⟨k, rfl⟩ := ho
  unfold orderFor
  omega

/-- Unconditional construction, including a non-conic obstruction. -/
theorem upper_interval_subset (hh : 3 ≤ h) (ho : Odd h) (hn : 6 ≤ n)
    (hlo : h + 2 ≤ n) (hhi : n ≤ 2 * h + 1) :
    ∃ P : Finset ℂ, P.card = n ∧ General P ∧ SingleInterior P 0 ∧
      (lines P).card = 3 * h ∧ ¬OnConic P ∧ P ⊆ model h := by
  have h0 := ho.pos
  have hs : insert 0 (roots h) ⊆ model h := insert_subset_insert 0 (subset_union_left ..)
  have hle : (insert 0 (roots h)).card ≤ n := by
    rw [card_insert_of_notMem (fun h => unit_ne (roots_unit h0 h) rfl), card_roots h0]
    omega
  obtain ⟨P, hP, hsub, hcard⟩ := exists_subsuperset_card_eq hs hle (by rwa [card_model h0 ho])
  have hp := hP (mem_insert_self ..)
  have hu : ∀ x ∈ P, x ≠ 0 → ‖x‖ = 1 :=
    fun _ hx he => rim_unit h0 ((mem_insert.mp (hsub hx)).resolve_left he)
  refine ⟨P, hcard, (general_model h0 ho).mono hsub,
    singleInterior_of_roots hh ((subset_insert _ _).trans hP) hp hu, ?_, ?_, hsub⟩
  · rw [card_lines, codes_of_one_more hh ho hP hsub (by omega), card_palette h0 ho]
  · exact not_onConic_of_five (S := P.erase 0)
      (by rw [card_erase_of_mem hp, hcard]; omega)
      (fun x hx => hu x (mem_erase.mp hx).2 (mem_erase.mp hx).1) (erase_subset ..) hp

theorem upper_interval (hh : 3 ≤ h) (ho : Odd h) (hn : 6 ≤ n)
    (hlo : h + 2 ≤ n) (hhi : n ≤ 2 * h + 1) :
    ∃ P : Finset ℂ, P.card = n ∧ General P ∧ SingleInterior P 0 ∧
      (lines P).card = 3 * h ∧ ¬OnConic P := by
  obtain ⟨P, hp, hg, hi, hd, hc, _⟩ := upper_interval_subset hh ho hn hlo hhi
  exact ⟨P, hp, hg, hi, hd, hc⟩

theorem upper_all (hn : 6 ≤ n) :
    ∃ P : Finset ℂ, P.card = n ∧ General P ∧ SingleInterior P 0 ∧
      (lines P).card = 3 * orderFor n ∧ ¬OnConic P := by
  apply upper_interval _ (orderFor_odd n) hn _ (orderFor_bounds n).1 <;>
    unfold orderFor <;> omega

theorem all_large_counterexamples (C n : ℕ) (hn : 2 * C + 6 ≤ n) :
    ∃ P : Finset ℂ, P.card = n ∧ General P ∧ SingleInterior P 0 ∧
      (lines P).card + C ≤ 2 * P.card ∧ ¬OnConic P := by
  obtain ⟨P, hp, hg, hi, hd, hc⟩ := upper_all (show 6 ≤ n by omega)
  exact ⟨P, hp, hg, hi, by unfold orderFor at hd; omega, hc⟩

end Directions
