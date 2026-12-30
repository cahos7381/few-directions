module

public import Lift30.Background.Rigidity.IsleCount

/-!
# Counting the centers of consecutive triples in a fixed cyclic direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Isle

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Mask
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M s z offset fuel mask rem : ℕ}
variable {pool : List ℕ} {W : Finset (Finset ℕ)}
open Symmetry

def centers (g : ℂ) (S : Finset ℂ) :=
  S.filter fun x => g*x∈S ∧ g⁻¹*x∈S

def middle (N : ℕ) (A : Finset ℕ) :=
  A.filter fun i => (1+i)%N∈A ∧ (N-1+i)%N∈A

theorem mapped (F : PlaneMap) (S : Finset ℂ) (x : ℂ) : F x∈S.image F ↔ x∈S := by
  rw [mem_image]
  simp [F.injective.eq_iff]

theorem centers_image (hp : 0<N) (hg : IsPrimitiveRoot g N) (hf : F∈Brace.group N)
    (S : Finset ℂ) : centers g (S.image F)=(centers g S).image F := by
  have hu : ‖g‖=1 := roots_unit hp ((mem_roots hp).mpr hg.pow_eq_one)
  have hi := inv_eq_of_mul_eq_one_right (unit_conj hu)
  rw [centers,centers,filter_image]
  congr 1
  refine filter_congr fun x _ => ?_
  rw [←mapped F S (g*x),←mapped F S (g⁻¹*x)]
  rcases Brace.group_mem.mp hf with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
  · simp only [rotation_apply (unit_ne (roots_unit hp hz)),mul_left_comm z]
  rw [and_comm]
  simp only [reflection_apply (unit_ne (roots_unit hp hz)),map_mul,map_inv₀,←hi,inv_inv,
    mul_left_comm z]

theorem grid_mem (hp : 0<N) (hg : IsPrimitiveRoot g N) (ha : A⊆range N) (i : ℕ) :
    g^i∈grid g A ↔ i%N∈A := by
  have he : g^(i%N)=g^i := by rw [hg.eq_orderOf,pow_mod_orderOf]
  rw [←he]
  constructor
  · intro h
    obtain ⟨j,hj,ht⟩ := mem_image.mp h
    rwa [←hg.pow_inj (mem_range.mp (ha hj)) (Nat.mod_lt _ hp) ht]
  exact fun h => mem_image_of_mem _ h

theorem centers_grid (hp : 0<N) (hg : IsPrimitiveRoot g N) (ha : A⊆range N) :
    centers g (grid g A)=grid g (middle N A) := by
  have hi : g^(N-1)=g⁻¹ := by
    rw [pow_sub₀ _ (hg.ne_zero hp.ne') hp,hg.pow_eq_one,pow_one,one_mul]
  change ((A.image (g^·)).filter fun x => g*x∈grid g A ∧ g⁻¹*x∈grid g A)=_
  rw [filter_image]
  refine congrArg (image (g^·)) (filter_congr ?_)
  intro i _
  rw [←hi,←pow_add,show g*g^i=g^(1+i) by rw [pow_add,pow_one],
    grid_mem hp hg ha,grid_mem hp hg ha]

end Turn.Isle

end Directions
