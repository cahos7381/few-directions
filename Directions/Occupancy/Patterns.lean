module

public import Directions.Occupancy.Sequence
public import Directions.Occupancy.Intersections

/-!
# Encoding close triples of slopes

From a fixed observer the 2k triples occupy disjoint ordered slope intervals.
At most k intervals can leave their initial block of K consecutive slope ranks.
All the remaining patterns lie in a universe of at most K³ k triples.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

def slopeSet (S : Finset ℂ) := (codes S).image chart

def bin (S : Finset ℂ) (K : ℕ) (t : ℝ) := Grid.rank (slopeSet S) t / K

theorem bin_mono (S : Finset ℂ) (K : ℕ) : Monotone (bin S K) :=
  fun _ _ h => Nat.div_le_div_right (Grid.rank_mono _ h)

theorem slope_mem {S : Finset ℂ} {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) (h : x.re < y.re) :
    slope x y ∈ slopeSet S :=
  mem_image_of_mem chart (code_sub_mem hy hx (ne_of_apply_ne _ h.ne'))

abbrev Pattern := ℝ × ℝ × ℝ

def allPatterns (S : Finset ℂ) (K : ℕ) := Blocks.triples (bin S K) (slopeSet S)

variable {S : Finset ℂ} {k K : ℕ}

theorem allPatterns_card (hp : 0 < K) (hd : (slopeSet S).card ≤ K * k) :
    (allPatterns S K).card ≤ K ^ 3 * k := by
  have hmod : ∀ t ∈ slopeSet S, Grid.rank (slopeSet S) t % K ∈ range K :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hp)
  have hc := Blocks.triples_upper (f := bin S K) hmod
    (fun _ hx _ hy hb he => Grid.rank_recover hx hy hb he)
  rw [card_range] at hc
  exact hc.trans ((Nat.mul_le_mul_right _ hd).trans_eq (by ring))

namespace Run

variable (r : Run S k) {i j : ℕ} {p q : ℂ}

def pattern (i : ℕ) (p : ℂ) : Pattern :=
  (slope (r.a i) p, slope (r.b i) p, slope (r.c i) p)

def close (K i : ℕ) (p : ℂ) : Prop :=
  bin S K (slope (r.a i) p) = bin S K (slope (r.c i) p)

instance decClose (K i : ℕ) (p : ℂ) : Decidable (r.close K i p) :=
  inferInstanceAs (Decidable (_ = (_ : ℕ)))

theorem inner_lt (hi : i < 2 * k) (hp : p ∈ r.observers) :
    slope (r.a i) p < slope (r.b i) p ∧ slope (r.b i) p < slope (r.c i) p :=
  ⟨(r.chain.slopes (r.ha hi) (r.hb hi) (r.obs_mem hp) (r.ab hi) (r.bp hi hp)).2,
    (r.chain.slopes (r.hb hi) (r.hc hi) (r.obs_mem hp) (r.bc hi) (r.cp hi hp)).2⟩

theorem outer_lt (hij : i < j) (hj : j < 2 * k) (hp : p ∈ r.observers) :
    slope (r.c i) p < slope (r.a j) p :=
  (r.chain.slopes (r.hc (hij.trans hj)) (r.ha hj) (r.obs_mem hp)
    (r.ca hij hj) (r.ap hj hp)).2

theorem pattern_inj (hi : i < 2 * k) : Set.InjOn (r.pattern i) ↑r.observers := by
  intro p hp q hq he
  have he' : slope (r.a i) p = slope (r.a i) q := congrArg Prod.fst he
  rcases lt_trichotomy p.re q.re with h | h | h
  · exact ((r.chain.slopes (r.ha hi) (r.obs_mem hp) (r.obs_mem hq)
      (r.ap hi hp) h).1.ne he').elim
  · exact r.chain.inj (r.obs_mem hp) (r.obs_mem hq) h
  · exact ((r.chain.slopes (r.ha hi) (r.obs_mem hq) (r.obs_mem hp)
      (r.ap hi hq) h).1.ne he'.symm).elim

theorem close_pattern (hi : i < 2 * k) (hp : p ∈ r.observers) (h : r.close K i p) :
    r.pattern i p ∈ allPatterns S K := by
  obtain ⟨hab, hbc⟩ := r.inner_lt hi hp
  have he : bin S K (slope (r.b i) p) = bin S K (slope (r.a i) p) :=
    le_antisymm ((bin_mono S K hbc.le).trans_eq h.symm) (bin_mono S K hab.le)
  exact Blocks.mem_triples.mpr
    ⟨⟨slope_mem (r.ha hi) (r.obs_mem hp) (r.ap hi hp),
      slope_mem (r.hb hi) (r.obs_mem hp) (r.bp hi hp),
      slope_mem (r.hc hi) (r.obs_mem hp) (r.cp hi hp)⟩,
      he, h.symm, hab.ne, (hab.trans hbc).ne, hbc.ne⟩

theorem diff_bin (hi : i < 2 * k) (hp : p ∈ r.observers) (h : ¬r.close K i p)
    (hij : i < j) (hj : j < 2 * k) :
    bin S K (slope (r.a i) p) < bin S K (slope (r.a j) p) := by
  obtain ⟨hab, hbc⟩ := r.inner_lt hi hp
  exact lt_of_lt_of_le ((bin_mono S K (hab.trans hbc).le).lt_of_ne h)
    (bin_mono S K (r.outer_lt hij hj hp).le)

theorem many_close (hK : 0 < K) (hd : (slopeSet S).card ≤ K * k) (hp : p ∈ r.observers) :
    k ≤ ((range (2 * k)).filter (fun i => r.close K i p)).card := by
  let B := (range (2 * k)).filter (fun i => ¬r.close K i p)
  have hb : B.card ≤ (range k).card := by
    apply card_le_card_of_injOn (fun i => bin S K (slope (r.a i) p))
    · intro i hi
      have hi' := mem_range.mp (mem_filter.mp hi).1
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hK).mpr
      rw [mul_comm]
      exact (Grid.rank_lt (slope_mem (r.ha hi') (r.obs_mem hp) (r.ap hi' hp))).trans_le hd
    · intro i hi j hj he
      obtain ⟨hi₀, hi'⟩ := mem_filter.mp hi
      obtain ⟨hj₀, hj'⟩ := mem_filter.mp hj
      have hi₁ := mem_range.mp hi₀
      have hj₁ := mem_range.mp hj₀
      exact le_antisymm
        (le_of_not_gt fun h => (r.diff_bin hj₁ hp hj' h hi₁).ne he.symm)
        (le_of_not_gt fun h => (r.diff_bin hi₁ hp hi' h hj₁).ne he)
  have he : ((range (2 * k)).filter (fun i => r.close K i p)).card + B.card = 2 * k :=
    (card_filter_add_card_filter_not _).trans (card_range _)
  rw [card_range] at hb
  omega

def patterns (K i : ℕ) := (r.observers.filter (r.close K i)).image (r.pattern i)

theorem pattern_count (hi : i < 2 * k) :
    (r.patterns K i).card = (r.observers.filter (r.close K i)).card := by
  rw [patterns, card_image_of_injOn ((r.pattern_inj hi).mono (coe_subset.mpr (filter_subset ..)))]

theorem patterns_le (hi : i ∈ range (2 * k)) : (r.patterns K i).card ≤ k :=
  (r.pattern_count (K := K) (mem_range.mp hi)).le.trans
    ((card_filter_le ..).trans_eq r.observers_card)

theorem patterns_sub (hi : i ∈ range (2 * k)) : r.patterns K i ⊆ allPatterns S K := by
  intro z hz
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
  exact r.close_pattern (mem_range.mp hi) (mem_filter.mp hp).1 (mem_filter.mp hp).2

theorem many_patterns (hK : 0 < K) (hd : (slopeSet S).card ≤ K * k) :
    k * k ≤ ∑ i ∈ range (2 * k), (r.patterns K i).card := by
  calc
    _ = ∑ _p ∈ r.observers, k := by rw [sum_const, smul_eq_mul, observers_card]
    _ ≤ ∑ p ∈ r.observers, ∑ i ∈ range (2 * k), if r.close K i p then 1 else 0 := by
      apply sum_le_sum
      intro p hp
      rw [sum_boole, Nat.cast_id]
      exact r.many_close hK hd hp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_boole, Nat.cast_id, r.pattern_count (mem_range.mp hi)]

end Run
end Directions
