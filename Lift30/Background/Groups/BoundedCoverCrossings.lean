module

public import Lift30.Background.Groups.BoundedCoverColors

/-!
# Mixed colors and the parity obstruction for all eight vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates Turn Turn.Shapes
variable {A B H U : Finset ℂˣ} {x y z p : ℂˣ} {P : Finset ℂ}
  {k a b n m N u v w h t l i j : ℕ}
theorem crossing_formula (hh : 0<h) (hs : A⊆cyc (2*h)) (he : restricted A=cyc (2*h)) :
    2*(lowerHalf A h).card*(upperHalf A h).card=2*h+∑ z∈dark h, excess A z := by
  have ht (z) (hz : z∈dark h) : s A z=2+excess A z := by
    rw [density,dark_diag hh hs hz,he,ite_eq_left (mem_sdiff.mp hz).1,zero_add]
  rw [←color_count hh hs,sum_congr rfl ht,sum_add_distrib,sum_const,dark_card hh,smul_eq_mul,
    mul_comm h]

theorem crossing_room (hh : 0<h) (bnd : Critical A 2) (he : restricted A=cyc (2*h))
    (hd : 2≤lost A) :
    h≤(lowerHalf A h).card*(upperHalf A h).card ∧
    (lowerHalf A h).card*(upperHalf A h).card<h+lost A := by
  have ha := bnd.sub.trans he.subset
  obtain ⟨c,hc,hv,ht⟩ := bnd.reflection hd
  have hn : c∉dark h := fun h' => ht.ne' (dark_diag hh ha h')
  have hx : insert c (dark h)⊆A*A := by
    refine insert_subset_iff.mpr ⟨hc,?_⟩
    rw [bnd.toFull.labels,he]
    exact sdiff_subset
  have hi := sum_le_sum_of_subset_of_nonneg (f:=excess A) hx (fun _ _ _ => Nat.zero_le _)
  rw [excess_sum,sum_insert hn] at hi
  have hm := crossing_formula hh ha he
  rw [mul_assoc] at hm
  omega

theorem eight (bnd : Critical A 2) (he : restricted A=cyc 26)
    (hd : lost A=2) : False := by
  have hv := crossing_room (by decide : 0<13) bnd he (by omega)
  have hn := bnd.size
  have hh := halves A 13
  generalize (lowerHalf A 13).card=x at *
  generalize (upperHalf A 13).card=y at *
  have : x≤8 := by omega
  interval_cases x <;> omega

end Pressure.Cover

end Directions
