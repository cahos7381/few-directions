/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.CGCyclicBand

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A finite set of phases and a one-step transition between consecutive levels. -/

namespace ComplexGap

namespace Cyclic

open scoped Topology

open Polynomial

variable {T : Finset Point} {p z : Point} {x q t : ℂ} {N : ℕ}

def domain (T : Finset Point) (q : ℂ) (N : ℕ) :=
  ((range N).biUnion fun j => nthRootsFinset N (q^j)).filter (·∈heightGroup T)

theorem mem_domain (hn : 0<N) :
    t∈domain T q N ↔ t∈heightGroup T ∧ ∃ j<N,t^N=q^j := by
  simp only [domain,mem_filter,mem_biUnion,mem_range,mem_nthRootsFinset hn]
  exact and_comm

theorem domain_one (T : Finset Point) (q : ℂ) (hn : 0<N) : 1∈domain T q N :=
  (mem_domain hn).mpr ⟨(heightGroup T).one_mem,0,hn,by rw [one_pow,pow_zero]⟩

theorem domain_step (hn : 0<N) (hq : q∈heightGroup T) (he : q≠0)
    (hx : x∈heightGroup T) (hj : ∃ j≤N,x^N=q^j) (ht : t∈domain T q N) :
    x*t∈domain T q N ∪ (domain T q N).image (q*·) := by
  obtain ⟨ht,i,hi,hi'⟩ := (mem_domain hn).mp ht
  obtain ⟨j,hj,hj'⟩ := hj
  have hh := (heightGroup T).mul_mem hx ht
  have hpow : (x*t)^N=q^(j+i) := by rw [mul_pow,hj',hi',pow_add]
  by_cases hl : j+i<N
  · exact mem_union_left _ ((mem_domain hn).mpr ⟨hh,_,hl,hpow⟩)
  apply mem_union_right
  refine mem_image.mpr ⟨x*t/q,(mem_domain hn).mpr ⟨?_,j+i-N,by omega,?_⟩,
    mul_div_cancel₀ _ he⟩
  · rw [div_eq_mul_inv]
    exact (heightGroup T).mul_mem hh (heightGroup_inv hq)
  rw [div_pow,hpow,div_eq_iff (pow_ne_zero _ he),←pow_add,Nat.sub_add_cancel (by omega)]

theorem Band.step (B : Band T p z N) (w : Point) (hw : w∈T)
    (t : ℂ) (ht : t∈domain T (p.2/z.2) N) :
    (p.2/w.2)*t∈domain T (p.2/z.2) N ∪ (domain T (p.2/z.2) N).image ((p.2/z.2)*·) :=
  domain_step B.pos (ratio_mem_heightGroup B.first B.last)
    (div_ne_zero (B.external p B.first) (B.external z B.last))
    (ratio_mem_heightGroup B.first hw) (B.weights w hw) ht

end Cyclic

open GrowthTypes

theorem cyclic_domain {T : Finset Point} {p₀ : Point} {x : ℂ}
    (ht : Admissible T) (hp₀ : p₀∈T) (hx : x≠0)
    (hh : ∀ z∈T, Tied (fun _ : Fin 1 => x) (p₀.2/z.2)) :
    ∃ p∈T, ∃ z∈T, Infinite (p.2/z.2) ∧ ∃ V : Finset ℂ, 1∈V ∧
      (∀ t∈V,t∈heightGroup T) ∧ (∀ w∈T,∀ t∈V,(p.2/w.2)*t∈V∪V.image ((p.2/z.2)*·)) := by
  obtain ⟨p,z,N,B⟩ := Cyclic.band ht hp₀ hx hh
  exact ⟨p,B.first,z,B.last,B.infinite,_,Cyclic.domain_one T (p.2/z.2) B.pos,
    fun _ h => ((Cyclic.mem_domain B.pos).mp h).1,B.step⟩

end ComplexGap

end Directions.Critical
