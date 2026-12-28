module

public import Directions.Conic.TypeReal

/-!
# Only the origin of the run and its reversal may be fixed as sets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem aperiodic (hn : 3≤n) (hd : Distinct g (2*n-2)) (hg : g≠0)
    (h : ∀ i<n, z*g^i∈arc g n) : z=1 := by
  have hz := h 0 (by omega)
  rw [pow_zero,mul_one] at hz
  obtain ⟨j,hj,rfl⟩ := mem_arc.mp hz
  by_cases he : j=0
  · rw [he,pow_zero]
  obtain ⟨l,hl,hk⟩ := mem_arc.mp (h (n-j) (by omega))
  rw [←pow_add,Nat.add_sub_of_le hj.le] at hk
  have := hd.inj hg (by omega) (by omega) hk
  omega

theorem pivot (hn : 3≤n) (hd : Distinct g (2*n-2)) (hg : ‖g‖=1)
    (h : ∀ i<n, z*conj (g^i)∈arc g n) : z=g^(n-1) := by
  have hz := h 0 (by omega)
  rw [pow_zero,map_one,mul_one] at hz
  obtain ⟨j,hj,rfl⟩ := mem_arc.mp hz
  by_cases he : j=n-1
  · rw [he]
  obtain ⟨l,hl,hk⟩ := mem_arc.mp (h (j+1) (by omega))
  apply (hd (l+1) (by omega) (by omega) _).elim
  rw [pow_succ,hk,mul_assoc,show conj (g^(j+1))*g=conj (g^j) by
    rw [pow_succ,map_mul,mul_assoc,mul_comm (conj g),unit_conj hg,mul_one],
    unit_conj (by rw [norm_pow,hg,one_pow])]

theorem fixes_power (hn : 3≤n) (hd : Distinct g (2*n-2)) (hg : ‖g‖=1)
    (hs : UnitSet S) (hc : 5≤S.card)
    (ha : S.image (·^e)=arc g n) (hF : S.image F=S) :
    F 1≠0 ∧ ((F=Symmetry.rotation (F 1) ∧ (F 1)^e=1) ∨
      (F=Symmetry.reflection (F 1) ∧ (F 1)^e=g^(n-1))) := by
  have hu (x : ℂ) (hx : x∈S) : ‖F x‖=1 := hs _ (hF ▸ mem_image_of_mem F hx)
  have h₀ := fixed_centre F hc hs hu
  have hz : F 1≠0 := fun h => one_ne_zero (F.injective (h.trans h₀.symm))
  have hm (i : ℕ) (hi : i<n) : ∃ x : ℂ, x^e=g^i ∧ (F x)^e∈arc g n := by
    have hx : g^i∈S.image (·^e) := by rw [ha];exact mem_arc.mpr ⟨_,hi,rfl⟩
    obtain ⟨x,hx,h⟩ := mem_image.mp hx
    refine ⟨x,h,?_⟩
    rw [←ha]
    exact mem_image_of_mem _ (hF ▸ mem_image_of_mem F hx)
  refine ⟨hz,?_⟩
  rcases Symmetry.orthogonal F h₀ hc hs hu with h|h
  · refine .inl ⟨h,aperiodic hn hd (unit_ne hg) ?_⟩
    intro i hi
    obtain ⟨x,hx,hy⟩ := hm i hi
    rwa [h,Symmetry.rotation_apply hz,mul_pow,hx] at hy
  refine .inr ⟨h,pivot hn hd hg ?_⟩
  intro i hi
  obtain ⟨x,hx,hy⟩ := hm i hi
  rwa [h,Symmetry.reflection_apply hz,mul_pow,←map_pow (starRingEnd ℂ),hx] at hy

end Turn.Shapes

end Directions
