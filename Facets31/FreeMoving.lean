/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeMaximum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Free

open Real Fibres Label IntermediateField
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {d r k : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}

theorem cost_two : cost 2 1 = 1 := by norm_num [cost,Nat.factorial]

theorem maximal_limit {T : ℕ → Finset Point} {p z : ℕ → Point} {q : ℕ → Fin d → ℂ}
    (hd : 2≤d)
    (h : ∀ᶠ k in atTop, Axes (T k) (p k) (z k) (q k) ∧ ¬Flat (T k) ∧
      (T k).card=d+1 ∧ rank (T k) (p k) (z k) (q k)=d-1) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => value d k (leastExcess (T k) k (mark k))) atTop
      (nhds (cost d (d-1))) := by
  rw [tendsto_order]
  have hd' : 0<d := by omega
  constructor
  · intro a ha
    filter_upwards [h,eventually_ge_atTop 2,uniform_lower hd' (by omega : 0<d-1) ha]
      with k hk hn hl
    obtain ⟨A,⟨hA,_⟩,he⟩ := minimum_attained (T k) hn (mark k)
    rw [←he]
    exact hl hk.1 hk.2.1 hk.2.2.2 A hA
  intro a ha
  filter_upwards [h,upper_min hd' ha] with k hk hu
  exact hu hk.1.toBase hk.2.2.1 _

theorem moving_triangle {p z w : ℕ → Point}
    (h : ∀ᶠ k in atTop, (p k).2≠0 ∧ (z k).2≠0 ∧ (w k).2≠0 ∧
      determinant (p k) (z k) (w k)≠0 ∧ AlgebraicIndependent ℚ (ratios (p k) (z k) (w k)))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => ((leastExcess {p k,z k,w k} k (mark k):ℝ)/k)^2*
      log k/log (log k)) atTop (nhds 1) := by
  rw [←cost_two]
  apply maximal_limit (d:=2) (p:=p) (z:=z) (q:=fun k => ratios (p k) (z k) (w k)) le_rfl
  filter_upwards [h] with k hk
  obtain ⟨hp,hz,hw,ht,hi⟩ := hk
  have hd := triangle_data hp hz hw hi
  have hn : ¬Flat {p k,z k,w k} := fun h => ht (h _ (by simp) _ (by simp) _ (by simp))
  have hne : p k≠z k := fun e => hd.distinct (congrArg Prod.snd e)
  have hne' : p k≠w k := by
    intro e
    rw [←e] at ht
    simp [determinant] at ht
  have hne'' : z k≠w k := by
    intro e
    rw [←e] at ht
    apply ht
    unfold determinant
    ring
  exact ⟨hd.toAxes,hn,by simp [hne,hne',hne''],triangle_rank hp hz hw ht _⟩


end Free

end Levels

end ComplexGap

end Directions.Critical
