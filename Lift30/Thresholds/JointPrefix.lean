/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.JointUniform
public import Lift30.Thresholds.FixedTraceField
/-!
# Sharp simultaneous general-position prefixes at the transition
-/

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Drop.Joint

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n M t k j q p Q b : ℕ} {x y α : ℝ} {f : ℕ → ℕ}

/-- At a stage, every optimal frame is full. The point and direction counts
are sharp and removing just one permitted direction strictly raises the degree. -/
structure Stage (t p : ℕ) : Prop where
  minimum : Minimum p t (t.totient/2)
  rigid : ∀ (P : Finset ℂ) (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K],
    General P → Over K P → P.card = p*t → (lines P).card ≤ layerBudget t p →
    2 * Module.finrank ℚ K ≤ t.totient → ∃ F, Full P K p t F
  strict : 2 ≤ p → t.totient/2 < degree (p*t) (layerBudget t p-1)

structure Prefix (t q : ℕ) : Prop where
  large : 7 ≤ t
  even : Even t
  stages : ∀ p, 0 < p → p ≤ q → Stage t p

theorem stages (h : Five) : ∃ N, ∀ t, N ≤ t → Even t →
    ∀ p, 0<p → Isolated p t → Stage t p := by
  obtain ⟨N,hN⟩ := (seven h).isolated
  obtain ⟨M,hM⟩ := h.uniform_degree
  refine ⟨max 7 (max N M),?_⟩
  intro t ht hev p hp hi
  have htp := Nat.le_mul_of_pos_left t hp
  obtain ⟨hmin,hr⟩ := hN p t hp (by omega) (by omega) hev hi
  refine ⟨hmin,hr,?_⟩
  intro hp'
  have hfit : p*t ≤ layerBudget t p - 1 := by
    have := Nat.mul_le_mul_right t hp'
    have := budget_id t hp
    omega
  obtain ⟨_,_,hf,_⟩ := hM _ _ (by omega) hfit
  obtain ⟨K,hK,hd,m,hm,P,hc,hg,hz,he⟩ := hf.1
  rw [card_slopes] at he
  by_contra! hdeg
  have hh : (lines P).card = layerBudget t p :=
    hmin.exact_count (no_three_iff.mp hg) (of_coordinates hz) hc
      (by omega) (show (lines P).card ≤ layerBudget t p by omega)
  omega

theorem Prefix.samples (h : Prefix t q) :
    ∃ (K : IntermediateField ℚ ℝ) (_ : FiniteDimensional ℚ K) (T : PlaneMap) (g : ℂ),
      2 * Module.finrank ℚ K = t.totient ∧ Parameter t g ∧ Realizes K T g t := by
  have ht := h.large
  have hw := Complex.isPrimitiveRoot_exp t (by omega)
  obtain ⟨hf,hd⟩ := realCyclo_degree (by omega) hw
  have hl := largest_trace (by omega) h.even hw
  obtain ⟨g,hg⟩ := hl.step
  obtain ⟨T,hT⟩ := hg.realize hl
  exact ⟨_,hf,T,g,hd,hg.parameter hl.admissible hd,hT⟩

/-- Every optimal coordinate sample at any intermediate stage with at least
two layers extends in place through every later stage. -/
theorem Prefix.extend (h : Prefix t q) (hp : 2 ≤ p) (hpq : p ≤ q)
    {P : Finset ℂ} {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
    (hg : General P) (hz : ∀ x ∈ P, PointOver K x)
    (hn : P.card = p*t) (hm : (lines P).card ≤ layerBudget t p)
    (hd : Module.finrank ℚ K ≤ t.totient/2) :
    ∃ T g, Parameter t g ∧ P = chain T g t p ∧ Realizes K T g t ∧
      ∀ w : ℂ, IsPrimitiveRoot w t → K = realCyclo w := by
  obtain ⟨F,hF⟩ := (h.stages p (by omega) hpq).rigid P K hg (of_coordinates hz)
    hn hm (by omega)
  exact hF.extend hz hp

theorem Prefix.cost (h : Prefix t q) (hp : 0<p) (hpq : p ≤ q) :
    price t p=t.totient/2 := (h.stages p hp hpq).minimum.degree_eq

theorem prefix_of_narrow (h : Five) :
    ∃ N, ∀ t, N ≤ t → ∀ k, 0 < k → Narrow k ((k+1)*t) (price t (k+1)) →
      Prefix t (k+1) := by
  obtain ⟨N,hN⟩ := (seven h).minimum
  obtain ⟨M,hM⟩ := stages h
  refine ⟨max 7 (max N M),?_⟩
  intro t ht k hk hn
  have htp := Nat.le_mul_of_pos_left t (show 0<k+1 by omega)
  have hf := budget_id t (show 0<k+1 by omega)
  have ho : Stair.Optimal ((k+1)*t) (layerBudget t (k+1)) (price t (k+1)) :=
    (hN _ _ (by omega) (by omega) (by omega)).2.2.2.2
  obtain ⟨u,hu,hφ,-⟩ := ho
  have he := hn.unique (by omega : 0<k+1) le_rfl hu hφ.ge
  subst u
  have hev := (hn.strict hk rfl (dvd_of_eq hφ.symm)
    (by have := Nat.totient_pos.mpr (by omega : 0<t);omega)).1
  refine ⟨by omega,hev,?_⟩
  intro p hp hp'
  apply hM t (by omega) hev p hp
  intro u hu ht'
  by_contra! hh
  exact ht'.ne' (hn.unique hp hp' hu (by omega))

def threshold (q : ℕ) : ℝ := q / (2*((q:ℝ)-1))

def blocked (t q : ℕ) : Prop := price t q < price t 2

theorem Prefix.unblocked (h : Prefix t q) (hq : 2 ≤ q) : ¬blocked t q := by
  rw [blocked,h.cost (by omega : 0<q) le_rfl,h.cost (by omega : 0<2) hq]
  exact lt_irrefl _

theorem prefix_below (h : Five) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hx : Tendsto (fun i => Z 2 (s i)) atTop (𝓝 x)) (hq : 2 ≤ q)
    (hlo : x < threshold q) : ∀ᶠ i in atTop, Prefix (s i) q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
  have hk : 0 < k := by omega
  have hq' : 0 < k+1 := by omega
  have hprof : profile x (k+1) < 1/(k:ℝ) := by
    refine lt_of_le_of_lt (min_le_right ..) ?_
    unfold threshold at hlo
    rw [Nat.cast_add_one, add_sub_cancel_right] at hlo
    rw [Nat.cast_add_one]
    field_simp at hlo ⊢
    linarith
  obtain ⟨r,hr,hr'⟩ := exists_between hprof
  obtain ⟨N,hN⟩ := prefix_of_narrow h
  have he := ((mulTop hq').comp hs).eventually (narrow hk (sub_pos.mpr hr'))
  filter_upwards [hs.eventually (eventually_ge_atTop N),he,
    (propagate h hs hx _ hq).eventually (gt_mem_nhds hr)] with i hi hm hz
  apply hN (s i) hi k hk
  apply hm
  change Z (k+1) (s i) < r at hz
  rw [z_height hq'] at hz
  rw [sub_sub_cancel]
  exact hz.le

end Directions.BandGap.Lift.Drop.Joint
