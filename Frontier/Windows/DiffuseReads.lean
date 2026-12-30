/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildOffset
public import Frontier.Windows.DiffuseIntensity

/-!
# Transferring the rational tests through genuine crossing directions
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

open Wiring
variable {P : ℕ → Finset ℂ} {D C : ℕ}
  {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window} {t i j k l : ℤ}

def testPairs (A : Finset ℂ) (C : ℕ) :=
  (Rich.tests C).biUnion (Rich.triples A)

theorem SlowLines.rare_tests (hl : SlowLines P D) (C : ℕ) :
    Rare P (fun _ n => testPairs (P n) C) := by
  intro _ q
  obtain ⟨b,hb,hb'⟩ := hl.bound
  let r := (Rich.tests C).card
  filter_upwards [hb' (Rich.power ((r*q)^2))] with n hn
  rcases Nat.eq_zero_or_pos r with hr|hr
  · have he := card_eq_zero.mp hr
    simp [testPairs,he]
  apply Nat.le_of_mul_le_mul_left _ hr
  rw [←mul_assoc]
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _ ∈ Rich.tests C, (P n).card^2 := by
      apply sum_le_sum
      intro a ha
      obtain ⟨h₁,h₂⟩ := Rich.ratios_ne ha
      exact (Rich.sparse_triples h₁ h₂ (hb n) hn).le
    _ = r*(P n).card^2 := by rw [sum_const,smul_eq_mul]

theorem Reads.reflect (h : Reads x S w) (hs : (system B).Swap x t i j) (hk : k ≠ l) :
    ∀ᶠ n in atTop, code (bead S w n j-bead S w n i) =
      code (bead S w n l-bead S w n k) → (system B).Swap x t k l := by
  by_cases ht : (system B).Swap x t k l
  · exact Eventually.of_forall fun _ _ => ht
  filter_upwards [h.no_fixed hk ht,h.cut_eq hs,h.col_diff t 0] with n hn hm hc he
  have h' : cut S w n i j = cut S w n k l := by
    unfold cut tick Directions.slope
    rw [he]
  exact (hn (by omega)).elim

theorem Reads.forbid (h : Reads x S w)
    (he : ∀ n, w n ∉ excluded (S n).points n (testPairs (S n).points C))
    (hs : (system B).Swap x t i j) :
    ∀ᶠ n in atTop, ∀ a ∈ Rich.tests C,
      Rich.combine (1-a) a (bead S w n i,bead S w n j) ∉ (S n).points := by
  filter_upwards [h.mem i,h.mem j,h.skipPairs (A:=fun n => testPairs (S n).points C) he hs]
    with n hi hj hn a ha hh
  exact hn (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hh⟩⟩)

def gate (x : State B) (N : ℕ) (Q : ℤ → ℂ) : Set ℂ :=
  {d | ∃ i ∈ Tail.axis N, ∃ j ∈ Tail.axis N, (system B).speed x i ≠ (system B).speed x j ∧
    code (Q j-Q i) = d}

theorem Reads.plot_eventually (h : Reads x S w) (hd : (system B).Travelling x)
    (he : ∀ n, w n ∉ excluded (S n).points n (testPairs (S n).points C)) (N : ℕ) :
    ∀ᶠ n in atTop, ∃ D G, (system B).RayPlot x C N (bead S w n) D G := by
  let A := Tail.axis N
  let Q := bead S w
  let V (n : ℕ) (t : ℤ) := wrap ((S n).atTime (w n) t)
  let F := system B
  have hp : ∀ᶠ n in atTop, ∀ i ∈ A, ∀ j ∈ A,
      (i ≠ j → Q n i ≠ Q n j) ∧
      (∀ t, F.Swap x t i j → code (Q n j-Q n i) = V n t) ∧
      (∀ t, F.Swap x t i j → ∀ a ∈ Rich.tests C,
        Rich.combine (1-a) a (Q n i,Q n j) ∉ (S n).points) ∧
      (∀ t, F.Swap x t i j → ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
        code (Q n j-Q n i) = code (Q n l-Q n k) → F.Swap x t k l) := by
    refine (eventually_all_finset A).mpr fun i _ =>
      (eventually_all_finset A).mpr fun j _ => ?_
    have hne : ∀ᶠ n in atTop, i ≠ j → Q n i ≠ Q n j := by
      by_cases hh : i = j
      · exact Eventually.of_forall fun _ hn => (hn hh).elim
      exact (h.ne hh).mono fun _ h' _ => h'
    by_cases hh : ∃ t, F.Swap x t i j
    · obtain ⟨t,ht⟩ := hh
      have hr : ∀ᶠ n in atTop, ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
          code (Q n j-Q n i) = code (Q n l-Q n k) → F.Swap x t k l := by
        refine (eventually_all_finset A).mpr fun k _ =>
          (eventually_all_finset A).mpr fun l _ => ?_
        by_cases hkl : k=l
        · exact Eventually.of_forall fun _ hn => (hn hkl).elim
        exact (h.reflect ht hkl).mono fun _ h' _ => h'
      filter_upwards [hne,h.swap ht,h.forbid he ht,hr] with n hn hs hf hr
      refine ⟨hn,fun u hu => ?_,fun _ _ => hf,fun u hu => ?_⟩
      · rw [h.single hu ht]
        exact (S n).code_at _ hs
      rw [h.single hu ht]
      exact hr
    filter_upwards [hne] with n hn
    exact ⟨hn,fun t ht => (hh ⟨t,ht⟩).elim,fun t ht => (hh ⟨t,ht⟩).elim,
      fun t ht => (hh ⟨t,ht⟩).elim⟩
  filter_upwards [hp,(eventually_all_finset A).mpr fun i _ => h.mem i] with n hp hm
  have hgate {i j : ℤ} (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j)
      (hg : code (Q n j-Q n i) ∈ gate x N (Q n)) : ∃ t, F.Swap x t i j := by
    obtain ⟨k,hk,l,hl,hkl,hg⟩ := hg
    exact ⟨_,(hp k hk l hl).2.2.2 _ (hd.contacts hkl) i hi j hj hne hg⟩
  refine ⟨V n,gate x N (Q n),?_,fun hi hj hs => (hp _ hi _ hj).2.1 _ hs,
    fun {i j} hi hj h' => ⟨i,hi,j,hj,h',rfl⟩,?_,?_⟩
  · exact fun i hi j hj ht => by_contra fun hn => (hp i hi j hj).1 hn ht
  · intro i j k hi hj hk h₁ h₂ hg heq
    obtain ⟨t,ht⟩ := hgate hi hj h₁ hg
    exact ⟨t,ht,(hp i hi j hj).2.2.2 t ht i hi k hk h₂ heq⟩
  intro a ha y hy z hz hyz hg hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  obtain ⟨t,ht⟩ := hgate hi hj (ne_of_apply_ne _ hyz) hg
  obtain ⟨k,hk,hk'⟩ := mem_image.mp hu
  apply (hp i hi j hj).2.2.1 t ht a ha
  rw [←hk']
  exact hm k hk

theorem Reads.plot (h : Reads x S w) (hd : (system B).Travelling x)
    (he : ∀ n, w n ∉ excluded (S n).points n (testPairs (S n).points C)) (N : ℕ) :
    ∃ Q D G, (system B).RayPlot x C N Q D G := by
  obtain ⟨n,hn⟩ := (h.plot_eventually hd he N).exists
  exact ⟨bead S w n,hn⟩

end Drawing

end Directions.BandGap.Lift.Rank.Wild
