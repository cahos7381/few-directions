/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoCompact
public import Frontier.Windows.BudgetRead

/-!
# Concentrating positive mass on a compact set of mixed readbacks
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
open Projection (spot)


open Shelves
variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}
  {D L k C j : ℕ}

variable {K : Set (State B)} {W : ℕ → Finset Tail.Window} {z : ℤ}

def patch (K : Set (State B)) (L : ℕ) := Metric.thickening (1 / ((L:ℝ)+1)) K

def mesh (K : Set (State B)) (S : Sheet B) (L : ℕ) :=
  (box S.points).filter fun w =>
    S.state w ∈ patch K L ∧ w ∉ excluded S.points L (testPairs S.points 0)

theorem Weak.nearby (e : Weak h φ ν) (hl : SlowLines P D)
    (hp : 0 < (ν : Measure (State B)) K) :
    ∃ q : ℕ, ∀ L : ℕ, ∀ᶠ n in atTop,
      (P (φ n)).card^2 ≤ q*(mesh K (sheet h (φ n)) L).card := by
  let μ := (ν : Measure (State B))
  have hn : 0 < μ.real K := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  obtain ⟨a,ha⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hn)).exists
  let k := a+1
  have hk : 0 < k := Nat.succ_pos _
  have hu : 1/(k:ℝ) < μ.real K := by simpa only [k,Nat.cast_add,Nat.cast_one] using ha
  obtain ⟨c,hc,hA⟩ := h.area
  refine ⟨c*(2*k),fun L => ?_⟩
  let A := patch K L
  have ho : IsOpen A := Metric.isOpen_thickening
  have hs : K ⊆ A := Metric.self_subset_thickening (by positivity) _
  have h₁ := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top μ A)).mpr
    (hu.trans_le (measureReal_mono hs))
  have h₂ := h₁.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto e.tends ho)
  have h₃ := e.increasing.tendsto_atTop.eventually ((hl.rare_tests 0).large h L (2*k))
  filter_upwards [eventually_lt_of_lt_liminf h₂,h₃] with n hn he
  let S := sheet h (φ n)
  let F := (box S.points).filter fun w => S.state w ∈ A
  let G := (box S.points).filter fun w => ¬skipPairs P (fun _ i => testPairs (P i) 0) L (φ n) w
  have hr : 1/(k:ℝ) < (run h (φ n) : Measure _).real A :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top _ _)).mp hn
  rw [run_mass h _ ho.measurableSet] at hr
  have hh := (div_lt_div_iff₀ (by exact_mod_cast hk : (0:ℝ)<k)
    (by exact_mod_cast card_pos.mpr (box_pos h (φ n)))).mp hr
  rw [one_mul,mul_comm] at hh
  have hm : (box S.points).card < k*F.card := by exact_mod_cast hh
  have ht : F ⊆ mesh K S L ∪ G := by
    intro w hw
    obtain ⟨hb,ha⟩ := mem_filter.mp hw
    by_cases he : skipPairs P (fun _ i => testPairs (P i) 0) L (φ n) w
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,ha,he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hb,he⟩)
  change 2*k*G.card ≤ (box S.points).card at he
  have hg := Nat.mul_le_mul_left k ((card_le_card ht).trans (card_union_le ..))
  rw [mul_add] at hg
  rw [mul_assoc] at he ⊢
  apply (hA (φ n)).trans
  apply Nat.mul_le_mul_left
  change (box S.points).card ≤ 2*k*(mesh K S L).card
  rw [mul_assoc]
  omega

def Table (S : ℕ → Sheet B) (w : ℕ → Tail.Window) : Prop :=
  ∀ n, w n ∉ excluded (S n).points n (testPairs (S n).points 0)

structure Pool (S : ℕ → Sheet B) (z : ℤ) (W : ℕ → Finset Tail.Window) : Prop where
  select : ∀ (p : ℕ → ℕ) (w : ℕ → Tail.Window), Tendsto p atTop atTop →
    (∀ n, w n ∈ W (p n)) → ∃ (g : ℕ → ℕ) (x : State B), Tendsto g atTop atTop ∧
      Core z x ∧ Reads x (S ∘ p ∘ g) (w ∘ g) ∧ Table (S ∘ p ∘ g) (w ∘ g)

theorem pool_mesh (hk : IsCompact K) (hc : ∀ x ∈ K, Core z x)
    {l : ℕ → ℕ} (hl : Tendsto l atTop atTop) :
    Pool S z (fun n => mesh K (S n) (l n)) := by
  constructor
  intro p w hp hw
  have h₁ (u : ℕ) := (mem_filter.mp (hw u)).2
  choose y hy hd using fun n => Metric.mem_thickening_iff.mp (h₁ n).1
  obtain ⟨x,hx,g,hg,hg'⟩ := hk.tendsto_subseq hy
  have h₂ := (hl.comp hp).comp hg.tendsto_atTop
  choose f hf ha using fun i => ((eventually_ge_atTop i).and
    (h₂.eventually (eventually_ge_atTop i))).exists
  have ht : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  let v := g ∘ f
  have hv : Tendsto v atTop atTop := hg.tendsto_atTop.comp ht
  have he := hc _ hx
  refine ⟨v,x,hv,he,⟨he.deep,he.valid,?_⟩,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hh : Tendsto (fun n => 1/((l (p (v n)):ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (h₂.comp ht)
    filter_upwards [Metric.tendsto_nhds.mp (hg'.comp ht) (ε/2) (half_pos hε),
      hh.eventually (gt_mem_nhds (half_pos hε))] with n hn hu
    exact lt_of_le_of_lt (dist_triangle _ (y (v n)) _) (by
      have hu' : dist ((S (p (v n))).state (w (v n))) (y (v n)) < ε/2 := (hd _).trans hu
      exact (add_lt_add hu' hn).trans_eq (add_halves ε))
  intro n he'
  apply (h₁ (v n)).2
  obtain ⟨⟨p',i⟩,hh,hpr⟩ := mem_image.mp he'
  have h₃ : n ≤ l (p (v n)) := ha n
  have hs : offsets n ⊆ offsets (l (p (v n))) :=
    product_subset_product (Icc_subset_Icc (by omega) (by omega)) (Icc_subset_Icc (by omega) (by omega))
  exact mem_image.mpr ⟨(p',i),(product_subset_product (Subset.refl _) hs) hh,hpr⟩

theorem Weak.pool (e : Weak h φ ν) (hl : SlowLines P D)
    (hp : ∃ᵐ x ∂(ν : Measure (State B)), ¬(system B).Three x ∧ ¬OneSpeed x) :
    ∃ (z : ℤ) (W : ℕ → Finset Tail.Window) (q : ℕ), Pool (sheet h ∘ φ) z W ∧
      ∀ᶠ n in atTop, (P (φ n)).card^2 ≤ q*(W n).card := by
  obtain ⟨z,K,hk,hp,hc⟩ := e.compact_origin hp
  obtain ⟨q,hq⟩ := e.nearby hl hp
  obtain ⟨l,hl',hl''⟩ := slow_diagonal (A:=fun n L =>
    (P (φ n)).card^2 ≤ q*(mesh K (sheet h (φ n)) L).card) hq
  exact ⟨z,_,q,pool_mesh hk hc hl',hl''⟩

end Drawing

end Directions.BandGap.Lift.Rank.Wild
