/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Dyadic.DyadicMaxPrices

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Transfer.Dyadic

open Levels RealModel
open scoped Topology

variable {d n s k : ℕ} {V : Finset (ℝ × ℝ)}

theorem minimax (hd : 1≤d) (hs : 2≤s) (hh : d≤s) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => Free.value d k (sSup (prices d s k (mark k))))
      atTop (𝓝 (Free.cost d (s-1))) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨n,rfl⟩ : ∃ n, s=n+1 := ⟨s-1,by omega⟩
    obtain ⟨P⟩ := plans hd hh
    obtain ⟨x,hx,_,_⟩ := Examples.independent (d+1)
    have hn : 1≤n := by omega
    rw [Nat.add_sub_cancel] at ha
    filter_upwards [Fibres.loglog_top.eventually (eventually_gt_atTop 0),
      (tendsto_order.mp (P.limit hx hn mark)).1 a ha] with k hℓ hv
    exact hv.trans_le (Free.value_mono hℓ
      (le_csSup (prices_bdd _ _ _ _) (P.mem_prices hn hx k _)) d)
  intro a ha
  filter_upwards [Free.possible_upper hd ha] with k hv
  exact hv _ _ (prices_complex _ _ _ _ (maximum hd hs hh k (mark k)))

theorem normalized (hd : 1≤d) (hs : 2≤s) (hh : d≤s) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => Cartesian.normalizer d *
      Free.value d k (sSup (prices d s k (mark k)))) atTop (𝓝 (↑(s-1:ℕ):ℝ)) := by
  rw [←Cartesian.norm_cost hd (s-1)]
  exact (minimax hd hs hh mark).const_mul _

theorem normalized_rational (hd : 1≤d) (hs : 2≤s) (hh : d≤s) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => Cartesian.normalizer d *
      Free.value d k (sSup (rationalPrices d s k (mark k)))) atTop (𝓝 (↑(s-1:ℕ):ℝ)) := by
  simp_rw [rationalPrices_eq]
  exact normalized hd hs hh mark

theorem fixed_rational (hd : 1≤d) (h : Grid V) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => Cartesian.normalizer d *
      Free.value d k (rationalLeast V k (mark k))) atTop (𝓝 0) := by
  simp_rw [h.least_eq]
  exact fixed_real hd h mark

theorem extremizers (hd : 1≤d) (hs : 2≤s) (hh : d≤s) (mark : ℕ → Bool) :
    ∃ V : ℕ → Finset (ℝ × ℝ), (∀ k, Eligible d s (V k) ∧
        Cartesian.leastExcess (V k) k (mark k) = sSup (prices d s k (mark k)) ∧
        rationalLeast (V k) k (mark k) = sSup (rationalPrices d s k (mark k))) ∧
      Tendsto (fun k => Cartesian.scaleExcess (V k) d mark k) atTop (𝓝 (↑(s-1:ℕ):ℝ)) := by
  choose V hV he using fun k => maximum hd hs hh k (mark k)
  refine ⟨V,fun k => ⟨hV k,he k,?_⟩,?_⟩
  · rw [rationalPrices_eq,(hV k).1.least_eq,he]
  simp_rw [Cartesian.scaleExcess,he]
  exact normalized hd hs hh mark

end Directions.Critical.ComplexGap.Transfer.Dyadic
