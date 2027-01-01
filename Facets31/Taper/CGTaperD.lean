/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Taper.CGTaperDBudget

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The second-order simplex upper bound with a size threshold uniform over the maps. -/

namespace ComplexGap

open Real TaperD

variable {d k : ℕ} {q : ℂ} {ε : ℝ} {W : Finset ℂ}

theorem simplex_upper_explicit (hd : 1≤d) (hk : 2≤k) (hw : W.card≤k)
    (hl : 16≤log (log k)) (ha : 2*((d:ℝ)+log d.factorial)≤log (log k))
    (hr : 2*buffer d (log d.factorial)≤log (log k))
    (hq : q≠0) (hi : Infinite q) (v : Fin d → ℂ) :
    ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧ ((TaperD.missed A q v).card:ℝ)*log k ≤
      (k:ℝ)*(d*log (log k)-log d.factorial+
        (buffer d (log d.factorial)+((W.card:ℝ)+2)*d)/log (log k)) := by
  have hL : 0<log (k:ℝ) := log_pos (by exact_mod_cast (show 1<k from hk))
  obtain ⟨s,n,S⟩ := scales (by exact_mod_cast hd : 1≤(d:ℝ)) (log_natCast_nonneg d.factorial)
    hL hl ha hr
  have hn : 1≤n := by exact_mod_cast S.height
  have hs : 1≤s := by exact_mod_cast S.width
  obtain ⟨A,hA,hc,hp⟩ := TaperD.finite hq hi v hs hn hw (TaperD.cost hk S)
  refine ⟨A,hA,hc,(mul_le_mul_of_nonneg_right hp hL.le).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (S.error (Nat.cast_nonneg _)) (by positivity)

theorem simplex_upper_marked (hd : 1≤d) (he : 0<ε) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℂ, q≠0 → Infinite q → ∀ v : Fin d → ℂ,
      ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧ ((TaperD.missed A q v).card:ℝ)*log k ≤
        (k:ℝ)*(d*log (log k)-log d.factorial+ε) := by
  let c := buffer d (log d.factorial)+((W.card:ℝ)+2)*d
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop W.card,Taper.large 16,
    Taper.large (2*((d:ℝ)+log d.factorial)),Taper.large (2*buffer d (log d.factorial)),
    Taper.large (c/ε)] with k hk hw hl ha hr hε
  intro q hq hi v
  obtain ⟨A,hA,hc,hp⟩ := simplex_upper_explicit hd hk hw hl ha hr hq hi v
  refine ⟨A,hA,hc,hp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by linarith only [hl] : 0<log (log k))]
  exact (div_le_iff₀' he).mp hε

theorem simplex_upper_second (hd : 1≤d) (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℂ, q≠0 → Infinite q → ∀ v : Fin d → ℂ,
      ∃ A : Finset ℂ, A.card=k ∧
        ((A.filter fun x => ∃ b∈insert 0 (univ.image v),q*x+b∉A).card:ℝ)*log k ≤
          (k:ℝ)*(d*log (log k)-log d.factorial+ε) := by
  filter_upwards [simplex_upper_marked hd he ∅] with k h
  intro q hq hi v
  obtain ⟨A,_,ha,hp⟩ := h q hq hi v
  exact ⟨A,ha,hp⟩

end ComplexGap

end Directions.Critical
