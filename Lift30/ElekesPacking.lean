/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ElekesAvoid

/-!
# Near-perfect packings of collinear groups under sparse pair restrictions
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift

variable {D J L k n : ℕ} {P X Y A : Finset ℂ} {T G : Finset (Finset ℂ)}

/-- The blocks are disjoint sets of k collinear points. -/
structure LinePacking (X : Finset ℂ) (k : ℕ) (T : Finset (Finset ℂ)) : Prop where
  good : ∀ A ∈ T, A ⊆ X ∧ A.card = k ∧ Collinear ℝ (A : Set ℂ)
  separate : (T : Set (Finset ℂ)).PairwiseDisjoint id

namespace LinePacking

theorem sub (h : LinePacking X k T) : T.biUnion id ⊆ X :=
  biUnion_subset.mpr (fun _ ht => (h.good _ ht).1)

theorem count (h : LinePacking X k T) : (T.biUnion id).card = k*T.card := by
  rw [card_biUnion h.separate]
  calc
    _ = ∑ _ ∈ T, k := sum_congr rfl fun _ ht => (h.good _ ht).2.1
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

theorem uncovered (h : LinePacking X k T) :
    (X \ T.biUnion id).card = X.card-k*T.card := by
  rw [card_sdiff_of_subset h.sub,h.count]

theorem insert_block (h : LinePacking X k T) (hs : A ⊆ X \ T.biUnion id) (hc : A.card=k)
    (hy : Collinear ℝ (A : Set ℂ)) : LinePacking X k (insert A T) := by
  have hd (U) (hu : U ∈ T) : Disjoint A U :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hs hx)).2 (mem_biUnion.mpr ⟨U,hu,hy⟩)
  constructor
  · intro U hu
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨hs.trans sdiff_subset,hc,hy⟩
    exact h.good _ hu
  intro U hu V hv huv
  change U ∈ insert A T at hu
  change V ∈ insert A T at hv
  rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
  · exact (huv rfl).elim
  · exact hd _ hv'
  · exact (hd _ hu').symm
  exact h.separate hu' hv' huv

theorem maximal (k : ℕ) (X : Finset ℂ) (G : Finset (Finset ℂ)) (hk : 0 < k) :
    ∃ T, LinePacking X k T ∧ (∀ A ∈ T, Avoids G A) ∧
      ¬∃ A ⊆ X \ T.biUnion id, A.card=k ∧ Collinear ℝ (A : Set ℂ) ∧ Avoids G A := by
  let F := X.powerset.powerset.filter fun T => LinePacking X k T ∧ ∀ A ∈ T, Avoids G A
  have hne : F.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),⟨by simp,?_⟩,by simp⟩⟩
    intro U hu
    exact (notMem_empty _ hu).elim
  obtain ⟨T,hT,hm⟩ := exists_max_image F Finset.card hne
  obtain ⟨ht,hp,hg⟩ := mem_filter.mp hT
  refine ⟨T,hp,hg,?_⟩
  rintro ⟨A,hs,hc,hy,ha⟩
  have hx : A ∉ T := by
    intro he
    obtain ⟨x,hx⟩ := card_pos.mp (hc.symm ▸ hk : 0 < A.card)
    exact (mem_sdiff.mp (hs hx)).2 (mem_biUnion.mpr ⟨A,he,hx⟩)
  have hq : insert A T ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset
      (mem_powerset.mpr (hs.trans sdiff_subset)) (mem_powerset.mp ht)),
      hp.insert_block hs hc hy,?_⟩
    intro U hu
    rcases mem_insert.mp hu with rfl|hu
    · exact ha
    exact hg _ hu
  have := hm _ hq
  rw [card_insert_of_notMem hx] at this
  omega

end LinePacking

/-- Every maximal packing in every subset is nearly complete, uniformly
over the forbidden graphs with at most L times the original size in edges. -/
theorem maximal_cover (D k J L : ℕ) (hd : 2 ≤ D) (hj : 0 < J) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → (lines P).card ≤ D*P.card →
      ¬ArbitraryChief P D → ∀ X ⊆ P, ∀ G : Finset (Finset ℂ),
      (∀ e ∈ G, e.card=2) → G.card ≤ L*P.card →
      ∀ T, LinePacking X k T →
      (¬∃ A ⊆ X \ T.biUnion id, A.card=k ∧ Collinear ℝ (A : Set ℂ) ∧ Avoids G A) →
      J*(X.card-k*T.card) < P.card := by
  obtain ⟨N,hN⟩ := dense_allowed D k J L hd hj
  refine ⟨N,?_⟩
  intro P hn hm hp X hs G hg hb T ht ht'
  rw [←ht.uncovered]
  exact lt_of_not_ge (fun h => ht' (hN P hn hm hp _ (sdiff_subset.trans hs) h G hg hb))

theorem pack_avoiding (D k J L : ℕ) (hd : 2 ≤ D) (hk : 0 < k) (hj : 0 < J) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → (lines P).card ≤ D*P.card →
      ¬ArbitraryChief P D → ∀ X ⊆ P, ∀ G : Finset (Finset ℂ),
      (∀ e ∈ G, e.card=2) → G.card ≤ L*P.card →
      ∃ T, LinePacking X k T ∧ (∀ A ∈ T, Avoids G A) ∧
        J*(X.card-k*T.card) < P.card := by
  obtain ⟨N,hN⟩ := maximal_cover D k J L hd hj
  refine ⟨N,?_⟩
  intro P hn hm hp X hs G hg hb
  obtain ⟨T,ht,ha,hu⟩ := LinePacking.maximal k X G hk
  exact ⟨T,ht,ha,hN P hn hm hp X hs G hg hb T ht hu⟩

/-- For fixed k, absence of the principal conic implies a near-perfect
packing by k-point collinear groups. -/
theorem line_packing (D k J : ℕ) (hd : 2 ≤ D) (hk : 0 < k) (hj : 0 < J) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → (lines P).card ≤ D*P.card →
      ArbitraryChief P D ∨
      ∃ T, LinePacking P k T ∧ J*(P.card-k*T.card) < P.card := by
  obtain ⟨N,hN⟩ := pack_avoiding D k J 0 hd hk hj
  refine ⟨N,?_⟩
  intro P hn hm
  by_cases hp : ArbitraryChief P D
  · exact Or.inl hp
  obtain ⟨T,ht,_,hu⟩ := hN P hn hm hp P (Subset.refl _) ∅ (by simp) (by simp)
  exact Or.inr ⟨T,ht,hu⟩

end Directions.BandGap.Lift
