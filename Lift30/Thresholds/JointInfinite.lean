/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.JointRecords
/-!
# Record orders, periodic recurrences and infinite optimal general-position chains
-/

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Drop.Joint

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n M t k j q p Q b : ℕ} {x y α : ℝ} {f : ℕ → ℕ}

variable {u r d : ℕ}

theorem isolated_iff (ht : 4≤t) (hq : 0<q) :
    Isolated q t ↔ ∀ u∈competitors t, u-t < 2*padding t q u := by
  constructor
  · intro h u hu
    obtain ⟨he,hφ⟩ := (competitor ht).mp hu
    by_contra! hh
    exact (h u ((allowed_iff (by omega) hq).mpr ⟨he.le,hh⟩) he).not_ge hφ
  intro h u hu hut
  by_contra! hh
  have he := h _ ((competitor ht).mpr ⟨hut,hh⟩)
  exact he.not_ge ((allowed_iff (by omega) hq).mp hu).2

theorem sparse.isolated (hs : sparse t) (q : ℕ) : Isolated q t :=
  fun u _ hu => hs u hu

theorem sparse_iff_period (ht : 4≤t) : sparse t ↔ period t=1 := by
  constructor
  · intro h
    have he : competitors t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu =>
      (h u ((competitor ht).mp hu).1).not_ge ((competitor ht).mp hu).2
    simp [period,he]
  intro hp u hu
  by_contra! hφ
  have ha := all_compete ht (show period t ∣ 1 by rw [hp]) (by decide)
    ((competitor ht).mpr ⟨hu,hφ⟩)
  have := ha.bounds.2
  norm_num [layerBudget] at this
  omega

theorem Range.top (h : Range t q) (hr : ∃ r, q=1+r ∧ period t ∣ r) :
    optimalLayer t q ∧ (2≤q → sharpLayer t q) := by
  obtain ⟨r,rfl,hr⟩ := hr
  have ht : 4≤t := by have := h.large;omega
  have hi := initial ht hr
  have ho := h.exact hi
  refine ⟨ho,fun hq => (h.sharp_iff hq).mpr ⟨ho,?_⟩⟩
  exact fun u hu => ((isolated_iff ht h.pos).mp hi u hu).le

theorem Range.bottom (h : Range t q) (hr : period t ∣ q) :
    ∀ u, t≤u → 2*price t q≤u.totient := by
  intro u hu
  rcases hu.eq_or_lt with rfl|hlt
  · exact h.ceiling
  have ht : 4≤t := by have := h.large;omega
  by_cases he : u.totient≤t.totient
  · exact h.upper (all_compete ht hr h.pos ((competitor ht).mpr ⟨hlt,he⟩))
  exact h.ceiling.trans (not_le.mp he).le

theorem Range.compare (h : Range t q) (hr : period t ∣ q) (h' : Range t p) :
    price t q ≤ price t p := by
  obtain ⟨u,hu,he,-⟩ := h'.minimum
  have ht := h.large
  have := h.bottom hr u ((allowed_iff (by omega) h'.pos).mp hu).1
  omega

theorem Range.by_record (h : Range t q) (hw : weakRecord t) : optimalLayer t q := by
  have ht := h.large
  exact h.optimal_iff.mpr fun u hu _ => hw u ((competitor (by omega : 4≤t)).mp hu).1

theorem Range.by_sparse (h : Range t q) (hq : 2≤q) (hs : sparse t) : sharpLayer t q := by
  have ht := h.large
  have hi := hs.isolated q
  exact (h.sharp_iff hq).mpr ⟨h.exact hi,
    fun u hu => ((isolated_iff (by omega) h.pos).mp hi u hu).le⟩

theorem Range.bottom_optimal (h : Range t q) (hr : period t ∣ q) :
    optimalLayer t q ↔ weakRecord t := by
  refine ⟨fun he u hu => ?_,h.by_record⟩
  exact (show t.totient=2*price t q from Eq.symm he).le.trans (h.bottom hr _ hu.le)

theorem Range.bottom_sharp (h : Range t q) (hq : 2≤q) (hr : period t ∣ q) :
    sharpLayer t q ↔ sparse t := by
  refine ⟨?_,h.by_sparse hq⟩
  intro hh u hu
  by_contra! he
  have ht := h.large
  have hc := (competitor (by omega : 4≤t)).mpr ⟨hu,he⟩
  have hp := padding_min hu.le (by omega)
    (show u ∣ q*t+0 by rw [add_zero];exact period_dvd hr hc)
  have := ((h.sharp_iff hq).mp hh).2 u hc
  omega

theorem range_eventually (h : Five) (ht : 7≤t) : ∀ᶠ q in atTop, Range t q := by
  obtain ⟨N,hN⟩ := range_law h
  filter_upwards [eventually_ge_atTop (N+1)] with q hq
  exact hN _ _ ht (by omega) (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega)))

theorem test_cycle (t N : ℕ) : ∃ q, N≤q ∧ period t ∣ q :=
  ⟨N*period t,Nat.le_mul_of_pos_right _ (period_pos t),Nat.dvd_mul_left ..⟩

theorem weak_iff_eventually (h : Five) (ht : 7≤t) :
    weakRecord t ↔ ∀ᶠ q in atTop, optimalLayer t q := by
  constructor
  · exact fun hw => (range_eventually h ht).mono fun _ he => he.by_record hw
  intro hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((range_eventually h ht).and hh)
  obtain ⟨q,hq,hp⟩ := test_cycle t N
  exact ((hN q hq).1.bottom_optimal hp).mp (hN q hq).2

theorem sparse_iff_eventually (h : Five) (ht : 7≤t) :
    sparse t ↔ ∀ᶠ q in atTop, sharpLayer t q := by
  constructor
  · intro hs
    filter_upwards [range_eventually h ht,eventually_ge_atTop 2] with q he hq
    exact he.by_sparse hq hs
  intro hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((range_eventually h ht).and hh)
  obtain ⟨q,hq,hp⟩ := test_cycle t (N+2)
  exact ((hN q (by omega)).1.bottom_sharp (by omega) hp).mp (hN q (by omega)).2

/-- Optimality with a strict one-direction penalty always recurs on the
residue one. On residue zero, the two properties test the two record conditions. -/
theorem recurrent (h : Five) (ht : 7≤t) :
    ∀ᶠ j : ℕ in atTop,
      sharpLayer t (1+period t*j) ∧
      (Even t → Stage t (1+period t*j)) ∧
      (optimalLayer t (period t*j) ↔ weakRecord t) ∧
      (sharpLayer t (period t*j) ↔ sparse t) := by
  have he := (mulTop (period_pos t)).eventually (range_eventually h ht)
  have ha : Tendsto (fun j => 1+period t*j) atTop atTop :=
    tendsto_atTop_mono (f:=fun j => period t*j) (fun _ => Nat.le_add_left ..)
      (mulTop (period_pos t))
  filter_upwards [he,ha.eventually (range_eventually h ht),
    (mulTop (period_pos t)).eventually (eventually_ge_atTop 2)] with j hl hr hj
  have hd : period t ∣ period t*j := Nat.dvd_mul_right ..
  change 2≤period t*j at hj
  exact ⟨(hr.top ⟨_,rfl,hd⟩).2 (by omega),fun ev => hr.stage ev (initial (by omega) hd),
    hl.bottom_optimal hd,hl.bottom_sharp hj hd⟩

/-- In the uniform range, an optimal prefix of unbounded length is equivalent
to being sparsely totient. One full cycle suffices to decide this. -/
theorem prefix_cycle (h : Five) :
    ∃ N, ∀ t, N≤t → (Prefix t (period t) ↔ sparse t) ∧
      (sparse t ↔ ∀ q, Prefix t q) := by
  obtain ⟨N,hN⟩ := range_law h
  refine ⟨max 7 N,?_⟩
  intro t ht
  have he : sparse t → ∀ q, Prefix t q := by
    intro hs q
    have ev := hs.even (by omega)
    refine ⟨by omega,ev,?_⟩
    intro p hp _
    have hf := Nat.le_mul_of_pos_left t hp
    exact (hN t p (by omega) hp (by omega)).stage ev (hs.isolated p)
  have hd : Prefix t (period t) → sparse t := by
    intro hh u hu
    have hi := (hh.stages _ (period_pos t) le_rfl).minimum.isolated
    by_contra! hφ
    have hc := (competitor (by omega : 4≤t)).mpr ⟨hu,hφ⟩
    exact (hi u (all_compete (by omega) dvd_rfl (period_pos t) hc) hu).not_ge hφ
  exact ⟨⟨hd,fun hs => he hs _⟩,he,fun hh => hd (hh _)⟩

theorem infinite_optimal_chains (h : Five) (N : ℕ) :
    ∃ t, N≤t ∧ sparse t ∧ (∀ q, Prefix t q) ∧
      ∃ (K : IntermediateField ℚ ℝ) (_ : FiniteDimensional ℚ K) (T : PlaneMap) (g : ℂ),
        2 * Module.finrank ℚ K = t.totient ∧ Parameter t g ∧ Realizes K T g t := by
  obtain ⟨M,hM⟩ := prefix_cycle h
  let d := N+M+1
  have hd : 0<d := Nat.succ_pos _
  have hb : d < cap d := lt_of_lt_of_le (cap_totient hd) (Nat.totient_le ..)
  have hs := cap_sparse hd
  have hp := (hM (cap d) (by have : d=N+M+1 := rfl;omega)).2.mp hs
  exact ⟨cap d,by have : d=N+M+1 := rfl;omega,hs,hp,(hp 2).samples⟩

end Directions.BandGap.Lift.Drop.Joint
