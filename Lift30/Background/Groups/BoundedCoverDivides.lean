module

public import Lift30.Background.Groups.BoundedCoverSubgroup

/-!
# A cyclic extremal order is prime to three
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
theorem Centered.large_host (bnd : Centered A k) :
    9*A.card<2*(restricted A).card+18 := by
  have h := budget A
  have hd := bnd.depth
  have hs := bnd.size
  rcases bnd.parity with rfl|rfl <;> nlinarith

theorem Centered.no_three (bnd : Centered A k) (hp : 0<N) (he : restricted A=cyc N) :
    ¬3∣N := by
  rintro ⟨h,rfl⟩
  have ht : 0<h := by omega
  have hv : cubes A⊆cyc h := by
    apply image_subset_iff.mpr
    intro x hx
    rw [cyc_mem ht,←pow_mul]
    exact (cyc_mem hp).mp (he ▸ bnd.sub hx)
  have hh : cubics A⊆cyc 3 := fun _ hz => (cyc_mem (by decide)).mpr (mem_filter.mp hz).2
  have ha := card_le_card hh
  rw [cyc_card (by decide : 0<3)] at ha
  have hu := bnd.cubic_bound (cyc_group ht) hv ha
  have hn := bnd.large_host
  rw [he,cyc_card hp,cyc_card ht] at hu
  rw [he,cyc_card hp] at hn
  omega

theorem Critical.no_three (bnd : Critical A k) (hd : 3≤lost A)
    (hp : 0<N) (he : restricted A=cyc N) : ¬3∣N := by
  obtain ⟨B,f,-,hb⟩ := bnd.normalize hd
  exact f.no_three hp (hb.trans he)

theorem lifts (hp : 0<N) (hf : FitsOrder P N) (hn : 6≤P.card) (hm : (lines P).card=N) :
    ∃ A, Full A (parityCost N) ∧ A.card=P.card ∧ restricted A=cyc N := by
  obtain ⟨A,ha,hc,ht⟩ := presentation hp hf
  have hs : A⊆cyc N := by
    intro x hx
    rw [←mem_coords,cyc_coords hp]
    exact ha (mem_coords.mpr hx)
  have he : restricted A=cyc N := by
    refine eq_of_subset_of_card_le ?_ (by rw [cyc_card hp,ht,hm])
    intro z hz
    obtain ⟨x,hx,y,hy,-,rfl⟩ := mem_restricted.mp hz
    exact (cyc_group hp).mul_mem (hs hx) (hs hy)
  refine ⟨A,⟨by omega,by rwa [he],by rw [he];exact cyc_group hp,cost_le hp ha,?_⟩,hc,he⟩
  unfold parityCost
  split <;> simp

end Pressure.Cover

end Directions
