/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.InternalQuad

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {T : Table} {g : ℕ → ℝ} {a n i j : ℕ} {u v u' v' x y r H L U K θ : ℝ}

theorem share_window (hg : Axis T g) (hn : 0 < n) (h : θ ≤ share a n g u v) :
    ∃ b m, Inside a n b m ∧ θ*n ≤ m ∧ ∀ k ∈ bar b m, band g u v k := by
  obtain ⟨b,m,h₁,h₂⟩ := (hg.slice u v).bar_eq a n
  unfold share mass hits at h
  rw [h₂,bar_size,le_div_iff₀ (by positivity)] at h
  exact ⟨b,m,h₁,h,fun _ hk => (mem_filter.mp (h₂.symm ▸ hk)).2⟩

theorem Table.Sample.band_pair (hs : T.Sample a n H) (hg : Axis T g)
    (hp : 0 < θ) (he : 200*T.E a n ≤ θ)
    (h : θ ≤ share a n g u v) (h' : θ ≤ share a n g u' v') :
    ∃ i j, band g u v i ∧ band g u' v' j ∧ T.Pair a n 0 H i j := by
  obtain ⟨b,m,hb,hm,hv⟩ := share_window hg hs.pos h
  obtain ⟨b',m',hb',hm',hv'⟩ := share_window hg hs.pos h'
  have he' : 200*T.E a n ≤ θ*discount 0 := by simpa [discount]
  obtain ⟨i,hi,j,hj,hh⟩ := hs.pair hp he' hb hm hb' hm'
  exact ⟨i,j,hv i hi,hv' j hj,hh⟩

/-- Uniform comparison of physical bands. The threshold θ applies to
the masses of the three input intervals, not to their physical widths. -/
def Transfers (T : Table) (a n : ℕ) (K θ : ℝ) :=
  ∀ {g : ℕ → ℝ}, Axis T g → ∀ {r L U u v u' v' : ℝ},
    θ ≤ share a n g (-r) 0 → θ ≤ share a n g L U → θ ≤ share a n g u v →
    0 < u' → room a n g v' →
    (∀ x y z t : ℝ, -r ≤ x ∧ x ≤ 0 → L ≤ y ∧ y ≤ U → u ≤ z ∧ z ≤ v →
      Quad x y z t → u' ≤ t ∧ t ≤ v') →
    share a n g u v ≤ K * share a n g u' v'

def shellCost (H : ℝ) := 200 + 2*ratioCap 0 H + 2*moveCost 0 H

theorem shellCost_one (hH : 1 ≤ H) : 1 ≤ shellCost H := by
  unfold shellCost
  linarith only [ratioCap_pos 0 hH,moveCost_pos 0 hH]

theorem Table.Sample.transfers (hs : T.Sample a n H) (hp : 0 < θ)
    (he : shellCost H * T.E a n ≤ θ) : Transfers T a n (shellCost H) θ := by
  intro g hg r L U u v u' v' ha hb hc hu hv hq
  have h₀ := T.E_nonneg a n
  have hr := ratioCap_pos 0 hs.cap
  have hm := moveCost_pos 0 hs.cap
  have hh : 200*T.E a n ≤ θ := by
    unfold shellCost at he
    linarith only [he,mul_nonneg hr.le h₀,mul_nonneg hm.le h₀]
  obtain ⟨i,j,hi,hj,hij⟩ := hs.band_pair hg hp hh ha hb
  have ht := hij.transport (hg.slice u v) (hg.slice u' v') (by
    intro k _ hk hk'
    have h := hq _ _ _ _ hi hj hk' (hg.quad hij hk)
    exact ⟨hg.inside hv hij.fst (hi.2.trans_lt (hu.trans_le h.1)) h.2,h⟩)
  change share a n g u v ≤ T.ratio a n 0 i j * share a n g u' v' + _ at ht
  have hs' := mul_le_mul_of_nonneg_right hij.ratio_le (share_nonneg a n g u' v')
  have hh' : 2*moveCost 0 H * T.E a n ≤ θ := by
    unfold shellCost at he
    linarith only [he,mul_nonneg hr.le h₀,h₀]
  have hh'' : 2*ratioCap 0 H ≤ shellCost H := by unfold shellCost;linarith only [hm]
  linarith only [ht,hs',hh',hc,mul_le_mul_of_nonneg_right hh'' (share_nonneg a n g u' v')]

theorem Transfers.shell (h : Transfers T a n K θ) (hg : Axis T g)
    (ha : θ ≤ share a n g (-r) 0) (hb : θ ≤ share a n g L U)
    (hr : 0 ≤ r) (hl : 0 < L) (hs : 512*r ≤ L) (hU : room a n g (16*U)) :
    share a n g (-r) 0 ≤ K * share a n g (L/16) (16*U) :=
  h hg ha hb ha (by positivity) hU
    (fun _ _ _ _ hx hy hz hq => hq.shell hr hs hx hy hz)

theorem Transfers.expand (h : Transfers T a n K θ) (hg : Axis T g)
    (ha : θ ≤ share a n g (-r) 0) (hb : θ ≤ share a n g L U)
    (hl : 0 < L) (hr : r ≤ U) (hU : room a n g (32*U)) :
    share a n g L U ≤ K * share a n g ((9/8)*L) (32*U) :=
  h hg ha hb hb (by positivity) hU
    (fun _ _ _ _ hx hy hz hq => hq.expand hl.le hr hx hy hz)

end Directions.BandGap.Lift.Polar
