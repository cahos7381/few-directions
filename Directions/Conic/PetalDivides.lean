module

public import Directions.Conic.PetalOrders

/-!
# Arithmetic restrictions on the containing order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


namespace Counts
variable (f : Counts n m h k r)
include f

theorem n_le : n≤m := by
  obtain ⟨-,hk,hn,hm,-⟩ := f
  have := Nat.mul_le_mul_right h (show k≤2*k-1 by omega)
  omega

theorem thick (hx : m+5≤2*n) : 2*r+2<h := by
  obtain ⟨-,_,_,_,_⟩ := f;omega

theorem cost : 2*k*h=m+h := by
  obtain ⟨-,_,hn,_,he⟩ := f
  rw [mul_assoc,←hn];omega

theorem price : h∣m := by
  obtain ⟨-,_,_,hm,_⟩ := f
  rw [hm];exact dvd_mul_left _ _

theorem next (hh : h∣N) (ha : m<N) : 2*k*h≤N := by
  obtain ⟨q,rfl⟩ := hh
  have hp := f.1
  have hm := f.2.2.2.1
  rw [hm,mul_comm h q] at ha
  rw [mul_comm h q]
  have := Nat.lt_of_mul_lt_mul_right ha
  exact Nat.mul_le_mul_right _ (by omega)

end Counts

namespace Frame
variable (f : Frame P F A H X)
include f

theorem factor (hn : 5≤P.card) (hN : 0<N) (he : FitsOrder P N) : H.card∣N := by
  have hu : UnitSet (P.image F) := by rw [f.eq];exact f.unit
  have hs := he.normal hN hn hu (f.eq.symm.subset (mem_coords.mpr f.one))
  rw [f.eq] at hs
  have hz : H⊆A*A :=
    (subset_mul_right H (show (1:ℂˣ)∈A*A from by simpa using mul_mem_mul f.one f.one)).trans
      f.stable.subset
  have hh : roots H.card⊆roots N := by
    rw [←f.group.coords_eq_roots]
    intro z hzz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hzz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp (hz hw)
    exact mul_mem_roots hN (hs (mem_coords.mpr hx)) (hs (mem_coords.mpr hy))
  have hp : IsPrimitiveRoot (cexp (2*Real.pi*Complex.I/H.card)) H.card :=
    isPrimitiveRoot_exp _ f.positive.ne'
  exact hp.dvd_of_pow_eq_one _ ((mem_roots hN).mp (hh ((mem_roots f.positive).mpr hp.pow_eq_one)))

theorem order (hn : 5≤P.card) (hN : 0<N) (he : FitsOrder P N) :
    H.card∣N ∧ (lines P).card+H.card≤N := by
  have ha := f.factor hn hN he
  have hl : (lines P).card<N := (he.count hN).lt_of_ne (fun h => f.fails (h ▸ he))
  exact ⟨ha, f.counts.cost ▸ f.counts.next ha hl⟩

end Frame

end Turn.Petals

end Directions
