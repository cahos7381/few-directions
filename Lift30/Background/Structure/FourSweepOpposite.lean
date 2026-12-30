module

public import Lift30.Background.Structure.FourSweepSymmetry

/-!
# The complete range of interior vacancy counts on antipodal arcs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Critical

open scoped Classical Pointwise
open Wiring Turn Phase Signed Turn.Petals Turn.Shapes
variable {P Q S V R : Finset ℂ} {F L : PlaneMap}
    {A B C X Y H U W T : Finset ℂˣ} {x y z p q a b c d w v t u s : ℂˣ}
    {g α β : ℂ} {i j k l h n m N r : ℕ}


open Turn.Margin

theorem double_is_paired : doubleArc g (2*k)=pairedArc g k := by
  rw [doubleArc,show (2*k+1)/2=k by omega,show 2*k/2=k by omega,twinSet,pairedArc]
  simp only [neg_one_mul]

theorem teeth_two (hi : 1≤ i) (hl : i+2≤k) :
    teeth k i+teeth k i+(teeth k (i+1)+teeth k (i+1))+4*(k-i-1)=2*(2*k) := by
  have hw (j : ℕ) (hj : j+1≤k) : teeth k j=j+1-(if j%2=0 then 1 else 0) := by
    rw [teeth,Shapes.width,min_eq_right hj,Nat.sub_eq_zero_of_le hj,Nat.sub_zero]
    simp [show j<2*k by omega]
  rw [hw i (by omega),hw (i+1) (by omega)]
  split_ifs <;> omega

theorem double_inside (hk : 3≤k) (hh : 2*k-1≤h) (hg : g=base (2*h))
    (hi : 1≤ i) (hl : i+2≤k) :
    Certificate (doubleArc g (2*k)) (4*(k-i-1)) := by
  subst g
  have hn : 0<2*h := by omega
  let g := base (2*h)
  have hu : ‖g‖=1 := (base_prim hn).norm'_eq_one hn.ne'
  have hz := unit_ne hu
  have hd : Distinct (g^2) (2*k-1) :=
    large_step ((base_prim hn).pow_of_dvd (by decide : 2≠0) (dvd_mul_right ..)) (by omega)
  have hn' : 5≤2*k := by omega
  have hs : products (doubleArc g (2*k))⊆roots (2*h) :=
    Rim.product_in hn (by rw [double_is_paired];exact Turn.paired_unit (base_prim hn) (by omega) _)
  have ht (j : ℕ) (hj : 1≤j) (hr : j≤k-1) : g^j∈products (doubleArc g (2*k)) :=
    (paired_list hn' hu hd).mpr (.inl ⟨_,hj,by omega,rfl⟩)
  have h₁ := ht i hi (by omega)
  have h₂ := ht (i+1) (by omega) (by omega)
  have h' : Near (products (doubleArc g (2*k))) (g^i) (g^(i+1)) := by
    rw [pow_succ] at h₂ ⊢
    exact base_close (by omega) hs h₁ h₂
  refine ⟨_,h₁,_,h₂,h'.1,h'.2,?_⟩
  rw [double_size hn' hu hd,tally_inside hn' hd hz (by omega),tally_inside hn' hd hz (by omega)]
  rw [show (2*k+1)/2=k by omega,show 2*k/2=k by omega]
  exact teeth_two hi hl

theorem double_between (hk : 3≤k) (hh : 2*k-1≤h) (hg : g=base (2*h))
    (hl : i+2≤k) : Certificate (doubleArc g (2*k)) (4*(k-i)-6) := by
  subst g
  have hn : 0<2*h := by omega
  let g := base (2*h)
  have hu : ‖g‖=1 := (base_prim hn).norm'_eq_one hn.ne'
  have hz := unit_ne hu
  have hd : Distinct (g^2) (2*k-1) :=
    large_step ((base_prim hn).pow_of_dvd (by decide : 2≠0) (dvd_mul_right ..)) (by omega)
  have hn' : 5≤2*k := by omega
  have hs : products (doubleArc g (2*k))⊆roots (2*h) :=
    Rim.product_in hn (by rw [double_is_paired];exact Turn.paired_unit (base_prim hn) (by omega) _)
  have ht (j : ℕ) (hr : j≤k-1) : -g^j∈products (doubleArc g (2*k)) :=
    (paired_list hn' hu hd).mpr (.inr ⟨j,by omega,rfl⟩)
  have h₁ := ht i (by omega)
  have h₂ := ht (i+1) (by omega)
  have h' : Near (products (doubleArc g (2*k))) (-g^i) (-g^(i+1)) := by
    rw [pow_succ,←neg_mul] at h₂ ⊢
    exact base_close (by omega) hs h₁ h₂
  refine ⟨_,h₁,_,h₂,h'.1,h'.2,?_⟩
  rw [double_size hn' hu hd,tally_between hn' hd hz (by omega),tally_between hn' hd hz (by omega)]
  unfold Shapes.width
  omega

end Turn.Critical

end Directions
