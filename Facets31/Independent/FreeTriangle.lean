/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.FreeLimit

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

def ratios (p z w : Point) : Fin 2 → ℂ := ![p.2/z.2,p.2/w.2]

theorem triangle_data (hp : p.2≠0) (hz : z.2≠0) (hw : w.2≠0)
    (hi : AlgebraicIndependent ℚ (ratios p z w)) :
    Full {p,z,w} p z (ratios p z w) := by
  have hq : Infinite (p.2/z.2) := trans_infinite (hi.transcendental 0)
  refine ⟨⟨⟨?_,by simp,by simp,?_⟩,by decide,hi,?_⟩,?_⟩
  · simpa using And.intro hp (And.intro hz hw)
  · exact fun h => hq.ne_one (by rw [h,div_self hz])
  · rw [Fin.forall_fin_two]
    exact ⟨⟨z,by simp,rfl⟩,w,by simp,rfl⟩
  intro u hu
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact Or.inl (div_self hp)
  · exact Or.inr ⟨0,rfl⟩
  exact Or.inr ⟨1,rfl⟩

theorem triangle_rank (hp : p.2≠0) (hz : z.2≠0) (hw : w.2≠0)
    (ht : determinant p z w≠0) (q : Fin d → ℂ) :
    rank {p,z,w} p z q = 1 := by
  have hn : twist p z w ≠ 0 := by
    rw [twist,bracket_formula _ _ _ hz hw]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hp) ht) (mul_ne_zero hz hw)
  have he : twist p z p = 0 := by simp [twist,bracket,chart,div_self hp]
  have he' : twist p z z = 0 := by simp [twist,bracket]
  have hs : Submodule.span (field q) (samples {p,z,w} p z : Set ℂ) =
      Submodule.span (field q) ({twist p z w} : Set ℂ) := by
    simp [samples,he,he']
  rw [rank,hs]
  exact finrank_span_singleton hn

theorem triangle (hp : p.2≠0) (hz : z.2≠0) (hw : w.2≠0)
    (ht : determinant p z w≠0) (hi : AlgebraicIndependent ℚ (ratios p z w))
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => ((leastExcess {p,z,w} k (mark k):ℝ)/k)^2*
      log k/log (log k)) atTop (nhds 1) := by
  have hn : ¬Flat {p,z,w} := fun h => ht (h _ (by simp) _ (by simp) _ (by simp))
  have hh := (triangle_data hp hz hw hi).limit hn mark
  rw [triangle_rank hp hz hw ht] at hh
  norm_num [cost,Nat.factorial] at hh
  exact hh


end Free

end Levels

end ComplexGap

end Directions.Critical
