/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverCubes

/-!
# Quantitative retention in the unextended weak limit

We intersect decreasing closed sets of admissible limiting roots. A
fixed nonzero loss is allowed, uniformly over all readback depths.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring

variable {B : ℝ} {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)} {x : State B} {q : ℕ} {G G' : Keep}

theorem antitone_price {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : ℕ → Set Ω} (ha : Antitone A) {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ n, μ.real (A n)ᶜ ≤ r) :
    μ.real (⋂ n, A n)ᶜ ≤ r := by
  rw [Set.compl_iInter]
  apply ENNReal.toReal_le_of_le_ofReal hr
  have hm : Monotone (fun n => (A n)ᶜ) :=
    fun i j hij => Set.compl_subset_compl.mpr (ha hij)
  rw [hm.measure_iUnion]
  refine iSup_le fun n => ?_
  exact (ENNReal.ofReal_toReal (measure_ne_top μ (A n)ᶜ)).symm.le.trans
    (ENNReal.ofReal_le_ofReal (hc n))

def retained (h : Boards P B) (G : Keep) :=
  ⋂ L, closure (choices h G L)

theorem retained_mono (hb : ∀ L n w, G L n w → G' L n w) :
    retained h G ⊆ retained h G' := by
  refine Set.iInter_mono fun L => closure_mono ?_
  rintro y ⟨n,hn,w,hw,hg,hs⟩
  exact ⟨n,hn,w,hw,hb _ _ _ hg,hs⟩

theorem retained_price (e : Weak h φ ν) (hq : 0 < q)
    (hm : ∀ L K : ℕ, L ≤ K → ∀ n w, G K n w → G L n w)
    (hG : ∀ L, ∀ᶠ n in atTop, q * #{w ∈ box (P n) | ¬G L n w} ≤ (box (P n)).card) :
    (ν : Measure (State B)).real (retained h G)ᶜ ≤ 1/q := by
  unfold retained
  apply antitone_price _ (by positivity)
  · intro L
    have ho : IsOpen (closure (choices h G L))ᶜ := isClosed_closure.isOpen_compl
    apply e.open_upper ho (by positivity)
    filter_upwards [hG L,eventually_ge_atTop L] with n hn hL
    have hp : 0 < ((box (P n)).card : ℝ) := by exact_mod_cast (box_pos h n).card_pos
    rw [run_mass h n ho.measurableSet,div_le_div_iff₀ hp (by positivity : 0 < (q:ℝ)),one_mul,
      mul_comm,←Nat.cast_mul,Nat.cast_le]
    refine (Nat.mul_le_mul_left q (card_le_card ?_)).trans hn
    intro w hw
    simp only [mem_filter] at hw ⊢
    exact ⟨hw.1,fun hg => hw.2 (subset_closure ⟨n,hL,w,hw.1,hg,rfl⟩)⟩
  intro L K hLK
  apply closure_mono
  rintro y ⟨n,hn,w,hw,hg,hs⟩
  exact ⟨n,hLK.trans hn,w,hw,hm _ _ hLK _ _ hg,hs⟩

theorem retained_read (hd : Deep x) (hv : Valid x.1) (hx : x ∈ retained h G) :
    ∃ (p : ℕ → ℕ) (w : ℕ → Tail.Window),
      Reads x (sheet h ∘ p) w ∧ Tendsto p atTop atTop ∧
        ∀ L, w L ∈ box (P (p L)) ∧ G L (p L) (w L) := by
  have hh (L : ℕ) : ∃ n, ∃ w ∈ box (P n), L ≤ n ∧ G L n w ∧
      dist x ((sheet h n).state w) < 1/((L:ℝ)+1) := by
    obtain ⟨y,⟨n,hn,w,hw,hg,rfl⟩,hy⟩ :=
      Metric.mem_closure_iff.mp (Set.mem_iInter.mp hx L) (1/((L:ℝ)+1)) (by positivity)
    exact ⟨n,w,hw,hn,hg,hy⟩
  choose p w hw hl hg he using hh
  refine ⟨p,w,⟨hd,hv,?_⟩,tendsto_atTop_mono hl tendsto_id,fun L => ⟨hw L,hg L⟩⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hε)] with L hL
  rw [dist_comm]
  exact (he L).trans hL

theorem arbitrarily {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : ℕ → ℕ → Set Ω)
    (h : ∀ q : ℕ, 0 < q → ∃ m : ℕ, 0 < m ∧ μ.real (A q m)ᶜ ≤ 1/q) :
    ∀ᵐ x ∂μ, ∀ r : ℕ, ∃ q ≥ r, ∃ m : ℕ, 0 < m ∧ x ∈ A q m := by
  refine ae_all_iff.mpr fun r => ?_
  rw [ae_iff]
  refine null_of_intensity (D:=1) fun q hq => ?_
  obtain ⟨m,hm,hh⟩ := h (q+r) (by omega)
  have hs : {x | ¬∃ a ≥ r, ∃ m : ℕ, 0 < m ∧ x ∈ A a m} ⊆ (A (q+r) m)ᶜ :=
    fun _ hx hh => hx ⟨q+r,by omega,m,hm,hh⟩
  rw [mul_comm,←le_div_iff₀ (by positivity : 0 < (q:ℝ))]
  exact (measureReal_mono hs).trans (hh.trans (one_div_le_one_div_of_le
    (by positivity) (by exact_mod_cast (Nat.le_add_right q r))))

end Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated
