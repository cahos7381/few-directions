module

public import Directions.Conic.FormMerge

/-!
# A disjoint cross interval prevents a complete internal orbit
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


theorem Model.no_round (o : Model A g c p q) (hs : Split g c p q) :
    Distinct g (2*p-2) := by
  have hl := o.len
  have hq := o.short
  have hm : ∀ z∈tile g c (p+q-1), z∉innerRun g 1 p :=
    fun _ hz hh => disjoint_left.mp hs hz (mem_union_left _ hh)
  intro k hk ht he
  apply o.barrier _ o.budget.left
    ⟨_,mem_first.mpr ⟨1,by omega,by omega,rfl⟩⟩
    (hm _ (mem_tile.mpr ⟨q-1,by omega,rfl⟩)) (hm _ (mem_tile.mpr ⟨q,by omega,rfl⟩))
  intro z hz
  obtain ⟨i,hi,hu,rfl⟩ := mem_first.mp hz
  by_cases hb : i+1≤2*p-3
  · exact mem_first.mpr ⟨i+1,by omega,hb,pow_succ' _ _⟩
  refine mem_first.mpr ⟨i+1-k,by omega,by omega,?_⟩
  rw [←pow_succ']
  calc
    _ = g^(i+1-k)*g^k := by rw [he,mul_one]
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel (by omega)]

theorem Model.no_square_period (o : Model A g c p q)
    (hi : 0 < i) (hl : i≤p+q-2) (he : g^i=1)
    (hj : g^j=c^2*g^k) : False := by
  have hv : (c^2)^i=1 := by
    have ht := congrArg (fun z : ℂ => z^i) hj
    simp only [mul_pow,←pow_mul] at ht
    rw [mul_comm j,pow_mul,he,one_pow,mul_comm k,pow_mul g i k,he,one_pow,mul_one] at ht
    rw [←pow_mul];exact ht.symm
  have hc : c∈roots (2*i) := by rw [mem_roots (by omega),pow_mul,hv]
  apply o.order (2*i) (by omega) (by omega)
  refine ⟨AffineEquiv.refl ℝ ℂ,?_⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  rw [o.runs] at hu
  rcases mem_twinSet.mp hu with ⟨l,-,rfl⟩|⟨l,-,rfl⟩
  · exact enlarged hi (power_root hi he _)
  exact mul_mem_roots (by omega) hc (enlarged hi (power_root hi he _))

end Turn.Shapes

end Directions
