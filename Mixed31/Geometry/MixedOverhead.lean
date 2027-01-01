/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.MixedConfigLower

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed

open Real Label
open scoped Pointwise Topology
variable {d r b k e C L : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A : Finset ℂ} {a κ ρ : ℝ}

open Two
variable {u x : ℂ} {S : Finset Chart} {W : Finset ℂ} {w : ℕ}

open Fibres Levels IntermediateField
variable {T : Finset Point} {p z : Point}

theorem add_overhead (d M N : ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ e : ℕ, e≤M*k → score d k (e+N)<score d k e+ε := by
  let b := (M:ℝ)+N+1
  have hb : 1≤b := le_add_of_nonneg_left (by positivity)
  have h₀ := zero_lt_one.trans_le hb
  have ht : Tendsto (fun k : ℕ => (d:ℝ)*b^d*N*(log k/(k:ℝ))) atTop (nhds 0) := by
    have hh : Tendsto (fun k : ℕ => log k/(k:ℝ)) atTop (nhds 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using hh.const_mul ((d:ℝ)*b^d*N)
  filter_upwards [eventually_ge_atTop 1,ht.eventually (gt_mem_nhds he)] with k hk hh e hu
  have hk' : 1≤(k:ℝ) := by exact_mod_cast hk
  have hp := zero_lt_one.trans_le hk'
  have hm : (e:ℝ)/k+N/k ≤ b := by
    have he₁ : (e:ℝ)/k≤M := (div_le_iff₀ hp).mpr (by exact_mod_cast hu)
    exact (add_le_add he₁ (div_le_self (by positivity) hk')).trans
      (le_add_of_nonneg_right zero_le_one)
  have hL := log_natCast_nonneg k
  rw [score,score,Nat.cast_add,add_div]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (Free.perturb d (by positivity) (by positivity) hb hm) hL) ?_
  rw [add_mul,add_lt_add_iff_left]
  apply lt_of_eq_of_lt _ hh
  ring

theorem decode_upper (h : Base T p z)
    (hu : ∀ y > a, ∀ V : Finset ℂ, ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, V⊆A ∧ A.card=k ∧
      score d k (leakage T p z A) < y) (W : Finset ℂ) {y : ℝ} (hy : a < y) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧ score d k (excess A T) < y := by
  obtain ⟨s,hs,hs'⟩ := exists_between hy
  filter_upwards [hu s hs (W.image (coord p z)),
    add_overhead d T.card (T.card^2) (sub_pos.mpr hs')] with k hk hh
  obtain ⟨B,hB,hk',hb⟩ := hk
  obtain ⟨A,hw,hA,ht⟩ := h.decode hB
  refine ⟨A,hw,hA.trans hk',lt_of_le_of_lt (score_mono d k ht) ?_⟩
  exact (hh _ (hk' ▸ Free.crude T p z B)).trans (by linarith only [hb])

theorem geometry_limit (T : Finset Point)
    (hl : ∀ x < a, ∀ᶠ k : ℕ in atTop, ∀ A : Finset ℂ, A.card=k →
      x < score d k (excess A T))
    (hu : ∀ y > a, ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, ({0,1} : Finset ℂ)⊆A ∧
      A.card=k ∧ score d k (excess A T) < y)
    (mark : ℕ → Bool) :
    Tendsto (fun k => score d k (leastExcess T k (mark k))) atTop (𝓝 a) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    filter_upwards [eventually_ge_atTop 2,hl x hx] with k hk hh
    obtain ⟨A,⟨hA,_⟩,he⟩ := minimum_attained T hk (mark k)
    rw [←he]
    exact hh A hA
  intro y hy
  filter_upwards [hu y hy] with k hk
  obtain ⟨A,hw,hA,he⟩ := hk
  exact lt_of_le_of_lt (score_mono d k (minimum_le hA (hw (by simp)) (hw (by simp)) _ _)) he


end Mixed

end ComplexGap

end Directions.Critical
