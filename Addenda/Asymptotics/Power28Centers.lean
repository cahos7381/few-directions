module

public import Addenda.Asymptotics.Power28Pack

/-!
# Local multiplicity and weighted separation of direction packets
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

variable {D T S : Finset ℂ} {q t r : ℝ} {i j N L : ℕ} {d x : ℂ}

theorem dilate_le (ht : 0 < t) (hr : 0 < r) (h : r ≤ q) (hu : q ≤ 1) (j : ℕ) :
    t/q^2 ≤ dilate t r j := by
  have hm := pow_le_pow_of_le_one hr.le (h.trans hu) (show 1 ≤ j+1 by omega)
  rw [pow_one] at hm
  exact div_le_div_of_nonneg_left ht.le (by positivity)
    (pow_le_pow_left₀ (by positivity) (hm.trans h) _)

theorem dilate_mono (ht : 0 < t) (hr : 0 < r) (hu : r ≤ 1) :
    Monotone (dilate t r) := by
  intro i j hij
  exact div_le_div_of_nonneg_left ht.le (by positivity)
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one hr.le hu (by omega)) _)

theorem Gradual.local_count (hg : Gradual D T q t r i) (hs : BandGap.Apart T (t/q^2))
    (hj : j ≤ i) (ht : t/q^2 ≤ dilate t r j) (hd : d ∈ T)
    (hS : S ⊆ T) (hclose : ∀ e ∈ S, dist d e ≤ 2*dilate t r j)
    (hN : 0 < N)
    (hlo : ∀ e ∈ S, N ≤ (node D (t/q^2) e).card)
    (hhi : (node D (t/q^2) d).card ≤ L*N) :
    S.card ≤ L*2^(j+1) := by
  have hsub : caps D S (t/q^2) ⊆ node D (4*dilate t r j) d := by
    intro u hu
    obtain ⟨e,he,hu⟩ := mem_biUnion.mp hu
    obtain ⟨hu,hdis⟩ := mem_node.mp hu
    refine mem_node.mpr ⟨hu,(dist_triangle _ e _).trans ?_⟩
    linarith [hclose e he,dist_nonneg (x := e) (y := u)]
  have hc := (card_le_card hsub).trans ((hg _ hd _ hj).trans
    (Nat.mul_le_mul_left _ hhi))
  rw [caps,card_biUnion (nodes_disjoint _ (hs.mono hS) le_rfl)] at hc
  have hl := sum_le_sum (s := S) (f := fun _ => N)
    (g := fun e => (node D (t/q^2) e).card) hlo
  rw [sum_const,smul_eq_mul] at hl
  exact Nat.le_of_mul_le_mul_right ((hl.trans hc).trans_eq (by ring)) hN

theorem Gradual.around (hg : Gradual D T q t r i) (hs : BandGap.Apart T (t/q^2))
    (hj : j ≤ i) (ht : t/q^2 ≤ dilate t r j)
    (hN : 0 < N) (hquota : ∀ e ∈ T,
      N ≤ (node D (t/q^2) e).card ∧ (node D (t/q^2) e).card ≤ L*N)
    (x : ℂ) :
    (node T (dilate t r j) x).card ≤ L*2^(j+1) := by
  rcases (node T (dilate t r j) x).eq_empty_or_nonempty with h|⟨d,hd⟩
  · simp [h]
  obtain ⟨hd,hdx⟩ := mem_node.mp hd
  refine hg.local_count hs hj ht hd (filter_subset _ _) ?_ hN
    (fun e he => (hquota e (mem_node.mp he).1).1) (hquota d hd).2
  intro e he
  apply (dist_triangle _ x _).trans
  rw [dist_comm d]
  linarith [(mem_node.mp he).2]

theorem Gradual.mono (hg : Gradual D T q t r i) (hs : S ⊆ T) :
    Gradual D S q t r i :=
  fun d hd => hg d (hs hd)

theorem greed (w : ℂ → ℕ) (hr : 0 < r)
    (hL : ∀ d ∈ T, (node T (2*r) d).card ≤ L) :
    ∃ S ⊆ T, BandGap.Apart S r ∧ (∑ d ∈ T, w d) ≤ L*∑ d ∈ S, w d := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with he|h
    · refine ⟨∅,empty_subset _,?_,by simp [he]⟩
      intro x hx
      exact (notMem_empty _ hx).elim
    obtain ⟨d,hd,hmax⟩ := exists_max_image T w h
    let A := node T (2*r) d
    have hA : A ⊆ T := filter_subset _ _
    have hdA : d ∈ A := mem_node.mpr ⟨hd,by rw [dist_self]; positivity⟩
    have hsub : T \ A ⊂ T := ⟨sdiff_subset,fun he => (mem_sdiff.mp (he hd)).2 hdA⟩
    have hL' (e) (he : e ∈ T \ A) : (node (T \ A) (2*r) e).card ≤ L :=
      (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hL _ (mem_sdiff.mp he).1)
    obtain ⟨S,hS,hsep,hcost⟩ := ih _ hsub hL'
    have hs : S ⊆ T := hS.trans sdiff_subset
    have hfar (e) (he : e ∈ S) : 2*r < dist d e :=
      lt_of_not_ge fun h' => (mem_sdiff.mp (hS he)).2 (mem_node.mpr ⟨hs he,h'⟩)
    have hdn : d ∉ S := fun h' => (mem_sdiff.mp (hS h')).2 hdA
    refine ⟨insert d S,insert_subset hd hs,?_,?_⟩
    · intro e he f hf hne
      have he' : e = d ∨ e ∈ S := mem_insert.mp he
      have hf' : f = d ∨ f ∈ S := mem_insert.mp hf
      rcases he' with rfl|he' <;> rcases hf' with rfl|hf'
      · exact (hne rfl).elim
      · exact hfar _ hf'
      · rw [dist_comm]
        exact hfar _ he'
      exact hsep he' hf' hne
    have hh : (∑ e ∈ A, w e) ≤ L*w d :=
      (sum_le_card_nsmul _ _ _ fun e he => hmax _ (hA he)).trans
        (Nat.mul_le_mul_right _ (hL _ hd))
    rw [← sum_sdiff hA,sum_insert hdn,mul_add,add_comm (L*w d)]
    exact Nat.add_le_add hcost hh

theorem Gradual.select (hg : Gradual D T q t r i) (hs : BandGap.Apart T (t/q^2))
    (hj : j ≤ i) (ht : t/q^2 ≤ dilate t r j) (hp : 0 < dilate t r j)
    (hN : 0 < N) (hquota : ∀ e ∈ T,
      N ≤ (node D (t/q^2) e).card ∧ (node D (t/q^2) e).card ≤ L*N)
    (w : ℂ → ℕ) :
    ∃ S ⊆ T, BandGap.Apart S (dilate t r j) ∧
      (∑ d ∈ T, w d) ≤ L*2^(j+1)*∑ d ∈ S, w d := by
  apply greed w hp
  intro d hd
  exact hg.local_count hs hj ht hd (filter_subset _ _) (fun e he => (mem_node.mp he).2)
    hN (fun e he => (hquota e (mem_node.mp he).1).1) (hquota d hd).2

end Directions.BandGap.Escape28.Power28

