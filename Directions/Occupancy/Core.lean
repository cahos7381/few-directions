module

public import Directions.Occupancy.Patterns
public import Directions.Occupancy.Intersections

/-!
# A positive proportion on a conic from a large set of hull vertices

This is a self-contained proof of the complete-pair case needed here of
the density phenomenon in Solymosi, Theorem 15 (arXiv:2206.00889).
The constants below are deliberately coarse.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {P V S : Finset ℂ} {K k C : ℕ}

namespace Run

variable (r : Run S k) {i j : ℕ} {p q : ℂ}

theorem matching (hi : i < 2 * k) (hj : j < 2 * k)
    (hp : p ∈ r.observers) (hq : q ∈ r.observers) (he : r.pattern i p = r.pattern j q) :
    Matches (r.a i) (r.b i) (r.c i) (r.a j) (r.b j) (r.c j) p q := by
  simp only [pattern, Prod.mk.injEq] at he
  exact ⟨det_of_slope_eq (r.ap hi hp) (r.ap hj hq) he.1,
    det_of_slope_eq (r.bp hi hp) (r.bp hj hq) he.2.1,
    det_of_slope_eq (r.cp hi hp) (r.cp hj hq) he.2.2⟩

theorem common_conic (K : ℕ) (hi : i < 2 * k) (hj : j < 2 * k) (hne : i ≠ j) :
    ∃ T ⊆ S, OnConic T ∧ (r.patterns K i ∩ r.patterns K j).card ≤ T.card := by
  let T := r.observers.filter fun p => r.pattern i p ∈ r.patterns K j
  have hs : T ⊆ S := fun _ h => r.obs_mem (mem_filter.mp h).1
  have hd := r.chain.bends _ (r.ha hi) _ (r.hb hi) _ (r.hc hi) (r.ab hi) (r.bc hi)
  have hm : ∀ p ∈ T, ∃ q, Matches (r.a i) (r.b i) (r.c i) (r.a j) (r.b j) (r.c j) p q := by
    intro p hp
    obtain ⟨hp', he⟩ := mem_filter.mp hp
    obtain ⟨q, hq, he'⟩ := mem_image.mp he
    exact ⟨q, r.matching hi hj hp' (mem_filter.mp hq).1 he'.symm⟩
  have hsub : r.patterns K i ∩ r.patterns K j ⊆ T.image (r.pattern i) := by
    intro a ha
    obtain ⟨h1, h2⟩ := mem_inter.mp ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h1
    exact mem_image_of_mem _ (mem_filter.mpr ⟨(mem_filter.mp hp).1, h2⟩)
  exact ⟨T, hs, (conic_from_matches hd.ne' (r.sides hi hj hne) hm).pull,
    (card_le_card hsub).trans card_image_le⟩

include r in
theorem conic (hp : 0 < K) (hk : 8 * K ^ 3 ≤ k) (hd : (slopeSet S).card ≤ K * k) :
    ∃ T ⊆ S, OnConic T ∧ k ≤ 8 * K ^ 3 * T.card := by
  have hk' : 0 < k := lt_of_lt_of_le (by positivity) hk
  obtain ⟨i, hi, j, hj, hne, he⟩ := Incidence.shared hk' hk (Finset.card_range _)
    (allPatterns_card hp hd) (fun _ h => r.patterns_sub h) (fun _ h => r.patterns_le h)
    (r.many_patterns hp hd)
  obtain ⟨T, ht, hc, hle⟩ := r.common_conic K (mem_range.mp hi) (mem_range.mp hj) hne
  exact ⟨T, ht, hc, he.trans (Nat.mul_le_mul_left _ hle)⟩

end Run

def chainThreshold (C : ℕ) := (2 * C) * (7 * (8 * (30 * C) ^ 3)) + 1
def coreCost (C : ℕ) := 15 * C * (8 * (30 * C) ^ 3)

theorem coreCost_pos (hc : 0 < C) : 0 < coreCost C := by unfold coreCost; positivity

theorem conic_core_of_chain (hc : 0 < C) (hn : chainThreshold C ≤ P.card)
    (hm : (lines P).card ≤ 2 * P.card) (ha : P.card ≤ C * V.card + 1)
    (hx : ∃ (F : PlaneMap) (Q : Finset ℂ), Q ⊆ P.image F ∧ V.card ≤ 2 * Q.card ∧ Chain Q) :
    ∃ T ⊆ P, OnConic T ∧ P.card ≤ coreCost C * T.card := by
  obtain ⟨F, Q, hq, hsize, hchain⟩ := hx
  let k := Q.card / 7
  have hq' : P.card ≤ (2 * C) * Q.card + 1 := by
    exact ha.trans (Nat.add_le_add_right ((Nat.mul_le_mul_left _ hsize).trans_eq (by ring)) 1)
  have hk : 8 * (30 * C) ^ 3 ≤ k := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 7)).mpr
    rw [mul_comm]
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (hn.trans hq')) (by positivity : 0 < 2 * C)
  have hk' : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hkP : P.card ≤ 15 * C * k := by
    have hbig : 14 ≤ k := (show 14 ≤ 8 * (30 * C) ^ 3 from
      (show 14 ≤ 8 * 30 ^ 3 by decide).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))).trans hk
    have ht : 2 * Q.card + 1 ≤ 15 * k := by unfold k at *; omega
    calc
      _ ≤ (2 * C) * Q.card + 1 := hq'
      _ ≤ (2 * C) * Q.card + C := by omega
      _ = C * (2 * Q.card + 1) := by ring
      _ ≤ C * (15 * k) := Nat.mul_le_mul_left _ ht
      _ = _ := by ring
  have hd : (slopeSet Q).card ≤ 30 * C * k := by
    calc
      _ ≤ (codes Q).card := card_image_le
      _ ≤ (codes (P.image F)).card := card_le_card (codes_mono hq)
      _ = (lines P).card := by rw [card_codes_affine, card_lines]
      _ ≤ 2 * P.card := hm
      _ ≤ 2 * (15 * C * k) := Nat.mul_le_mul_left 2 hkP
      _ = _ := by ring
  obtain ⟨r⟩ := hchain.run (show 7 * k ≤ Q.card from Nat.mul_div_le Q.card 7)
  obtain ⟨S, hs, he, ht⟩ := r.conic (by positivity) hk hd
  refine ⟨S.image F.symm, ?_, he.image_affine F.symm, ?_⟩
  · have := image_mono F.symm (hs.trans hq)
    rwa [image_affine_symm] at this
  · rw [card_image_of_injective _ F.symm.injective, coreCost, mul_assoc (15 * C)]
    exact hkP.trans (Nat.mul_le_mul_left _ ht)

/-- Quantitative conic extraction for a set of which at least 1/C are vertices.
No other theorem on point configurations is assumed. -/
theorem conic_core (hc : 0 < C) (hn : chainThreshold C ≤ P.card)
    (hg : General P) (hm : (lines P).card ≤ 2 * P.card)
    (hv : ∀ x ∈ V, Vertex P x) (ha : P.card ≤ C * V.card) :
    ∃ T ⊆ P, OnConic T ∧ P.card ≤ coreCost C * T.card := by
  exact conic_core_of_chain (V := V) hc hn hm (by omega) (extract_chain hg hv)

/-- A large subset in convex position suffices, even if it lies inside the hull. -/
theorem conic_core_of_subset (hc : 0 < C) (hn : chainThreshold C ≤ P.card)
    (hg : General P) (hm : (lines P).card ≤ 2 * P.card)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (ha : P.card ≤ C * V.card) :
    ∃ T ⊆ P, OnConic T ∧ P.card ≤ coreCost C * T.card := by
  obtain ⟨F, Q, hh, he, hq⟩ := extract_chain (hg.mono hs) hv
  exact conic_core_of_chain (V := V) hc hn hm (by omega) ⟨F, Q, hh.trans (image_mono F hs), he, hq⟩

end Directions
