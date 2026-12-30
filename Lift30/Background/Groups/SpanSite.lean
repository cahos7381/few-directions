module

public import Lift30.Background.Groups.SpanBlock

/-!
# Spacing the connectors and clipping them at the far end
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Join

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Full
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {s z M L₀ : ℕ}

theorem site_near (hd : 0<d) (hz : d+e+2≤z) (hl : z<2*d+l*(d+e+1)) (hs : 2*d≤s) (hu : s≤z) :
    ∃ i<l, d<site d e z i ∧ site d e z i+e<z ∧ site d e z i≤s ∧ s≤site d e z i+d+e := by
  let i := (s-2*d)/(d+e+1)
  have hi : i<l := (Nat.div_lt_iff_lt_mul (by omega : 0<d+e+1)).mpr (by omega)
  have hx : i*(d+e+1)≤s-2*d := Nat.div_mul_le_self ..
  have hy : s-2*d< i*(d+e+1)+(d+e+1) := by
    rw [←Nat.succ_mul,Nat.mul_comm i.succ]
    exact Nat.lt_mul_div_succ _ (by omega)
  exact ⟨i,hi,by unfold site;omega⟩

theorem joined_bound (ha : EndBlock A a d) (hb : Mixed A B d e) (hz : d+e+2≤z) :
    joined A B d e z l⊆range (z+d+1) := by
  intro i hi
  rw [mem_range]
  rcases mem_union.mp hi with h|h
  · rcases mem_union.mp h with h|h
    · have := mem_range.mp (ha.bound h)
      omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := mem_range.mp (ha.bound hj)
    omega
  obtain ⟨k,-,hk⟩ := mem_biUnion.mp h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
  have := mem_range.mp (hb.bound hj)
  unfold site
  omega

theorem joined_top (ha : EndBlock A a d) :
    Ico (z+d+1-a) (z+d+1)⊆joined A B d e z l := by
  intro i hi
  rw [mem_Ico] at hi
  have := ha.lower
  apply back
  exact mem_image.mpr ⟨i-z,ha.finish (mem_Ico.mpr (by omega)),by omega⟩

end Turn.Join

end Directions
