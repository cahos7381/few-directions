module

public import Lift30.Background.Structure.BorderFullBuild

/-!
# A single gap works for n at least six and for all larger orders at five
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


theorem five_labels (hN : 9≤N) (hg : IsPrimitiveRoot g N) :
    (products (block g 3 2 1)).card=8 := by
  have o : Layout g 3 2 1 N := ⟨by decide,by decide,by decide,by decide,by omega,hg⟩
  have hv : products (block g 3 2 1)=(insert 9 (Icc 1 7)).image (fun i : ℕ => g^i) := by
    ext x
    rw [o.labels,mem_image]
    apply exists_congr
    intro j
    rw [mem_insert,mem_Icc]
    unfold occupied
    exact and_congr_left (fun _ => by omega)
  rw [hv,card_image_of_injOn]
  · rw [card_insert_of_notMem (by simp),Nat.card_Icc]
  intro i hi j hj he
  have hz := hg.ne_zero (by omega)
  simp only [mem_coe,mem_insert,mem_Icc] at hi hj
  have hh : i-1=j-1 := by
    apply (large_step hg le_rfl).inj hz (by omega) (by omega)
    apply mul_right_cancel₀ hz
    rw [←pow_succ,←pow_succ,Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
    exact he
  omega

theorem five_realized (hN : 9≤N) : Realized 5 8 2 N := by
  have h := base_prim (by omega : 0<N)
  have o : Layout (base N) 3 2 1 N := ⟨by decide,by decide,by decide,by decide,by omega,h⟩
  exact o.realized rfl (five_labels hN h)

theorem same_realized (hn : 6≤n) :
    Realized n (2*n-2) 2 (2*n-2) := by
  let p := (n+1)/2
  let q := n/2
  have hp : 3≤p := by unfold p;omega
  have hq : 3≤q := by unfold q;omega
  have he : p+q=n := by unfold p q;omega
  have o : Layout (base (2*n-2)) p q 1 (2*n-2) :=
    ⟨hp,by omega,by unfold p q;omega,by unfold p q;omega,by omega,base_prim (by omega)⟩
  have hc := (o.cover (by omega)).mpr (.inl ⟨by decide,by omega⟩)
  have hh := o.realized rfl (by rw [hc,card_roots (by omega)] : (products (block _ p q 1)).card=2*n-2)
  rwa [he] at hh

end Turn.Margin

end Directions
