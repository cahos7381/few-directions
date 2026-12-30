module

public import Lift30.Background.Supports.StretchThreshold

/-!
# Unique repeated direction and distinct squares away from its fixed points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Energy Incidence
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q u' v' : G}
variable (f : Focus A k c)
include f

theorem Focus.live : c∈restricted A := by
  by_contra h
  have hh := f.central
  rw [excess,empty h,card_empty] at hh
  have := f.loss
  omega

theorem Focus.only (he : 0<excess A z) : z=c := by
  by_contra hn
  have hz : z∈restricted A := by
    by_contra h
    rw [excess,empty h,card_empty] at he
    omega
  have h : ({z,c} : Finset G)⊆A*A := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨restricted_subset _ hz,restricted_subset _ f.live⟩
  have hs := sum_le_sum_of_subset_of_nonneg (f:=excess A) h (fun _ _ _ => Nat.zero_le _)
  rw [excess_sum,sum_insert (by simpa using hn : z∉({c} : Finset G)),sum_singleton,f.central] at hs
  omega

theorem Focus.cross (hx : x∈A) (hy : y∈A) (hp : p∈A) (hq : q∈A)
    (hxy : x≠y) (hpq : p≠q) (hpx : p≠x) (hpy : p≠y) (he : x*y=p*q) :
    x*y=c := by
  have ht : p∈endpoints A (x*y) := by rw [he];exact endpoint hp hq hpq
  have hu : y∈endpoints A (x*y) := by rw [mul_comm];exact endpoint hy hx hxy.symm
  exact f.only (Nat.sub_pos_of_lt (two_lt_card.mpr
    ⟨p,ht,x,endpoint hx hy hxy,y,hu,hpx,hpy,hxy⟩))

theorem Focus.fixed : ∃ p∈A, p*p=c := by
  have ht : (1:G)∈torsion A := by
    obtain ⟨x,hx,-⟩ := mem_restricted.mp f.live
    exact mem_filter.mpr ⟨by simpa using div_mem_div hx hx,one_mul _⟩
  have hp := (card_pos.mpr ⟨_,ht⟩).trans_le f.quota
  rw [←f.full] at hp
  obtain ⟨p,hp⟩ := card_pos.mp hp
  exact ⟨p,mem_filter.mp hp⟩

theorem Focus.complete (hp : p∈A) (he : p*p=c) (ht : z∈torsion A) : p*z∈A := by
  have hh := f.full
  rw [←he,diag_at hp] at hh
  have ha : ((torsion A).filter fun z => z∈translate p⁻¹ A)=torsion A :=
    eq_of_subset_of_card_le (filter_subset ..) (hh ▸ f.quota)
  have hv := (mem_filter.mp (ha.symm ▸ ht :
    z∈(torsion A).filter fun z => z∈translate p⁻¹ A)).2
  rwa [mem_translate_inv,inv_inv] at hv

theorem Focus.square (hx : x∈A) (hy : y∈A) (hn : x*x≠c) (he : x*x=y*y) : x=y := by
  by_contra h
  obtain ⟨p,hp,hc⟩ := f.fixed
  have ht : x/y∈torsion A := mem_filter.mpr ⟨div_mem_div hx hy,by
    rw [div_mul_div_comm,he,div_self']⟩
  have hq := f.complete hp hc ht
  have hb : p*(x/y)*(p*(x/y))=c := by rw [mul_mul_mul_comm,(mem_filter.mp ht).2,mul_one,hc]
  have hu : x≠p := fun hh => hn (by rwa [hh])
  have hv : y≠p := fun hh => hn (by rwa [he,hh])
  have hw : y≠p*(x/y) := fun hh => hn (by rw [he,hh,hb])
  have hh := f.cross hx hp hy hq hu hw (Ne.symm h) hv (by
    rw [mul_left_comm y,mul_div_cancel,mul_comm])
  exact hu (mul_right_cancel (hh.trans hc.symm))

end Pressure

end Directions
