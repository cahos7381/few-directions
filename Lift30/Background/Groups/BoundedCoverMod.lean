module

public import Lift30.Background.Groups.BoundedCoverBlend

/-!
# Consequences of the triple congruence when cubing is injective
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q : G} {l i j : ℕ}
variable {H X Y U V : Finset G}
def CubeInj (A : Finset G) := Set.InjOn (fun x : G => x^3) (↑(restricted A))
def SqInj (A : Finset G) := Set.InjOn (fun x : G => x*x) (↑(restricted A))

variable (bnd : Centered A k)
include bnd

theorem Centered.perm (hi : CubeInj A) : cubes A=A := by
  apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ hx => bnd.cube hx))
  have ha : Set.InjOn (fun x : G => x^3) (↑A) := hi.mono bnd.sub
  exact (card_image_of_injOn ha).ge

theorem Centered.hits (hi : CubeInj A) (z : G) :
    countAt A z=if z∈A then 1 else 0 := by
  by_cases hz : z∈A
  · rw [ite_eq_left hz,countAt]
    have hc : z∈cubes A := (bnd.perm hi).symm.subset hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    apply card_eq_one.mpr
    refine ⟨x,?_⟩
    ext y
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => hi (bnd.sub h.1) (bnd.sub hx) h.2,by rintro rfl;exact ⟨hx,rfl⟩⟩
  rw [ite_eq_right hz,countAt,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro x hm
  obtain ⟨hx,rfl⟩ := mem_filter.mp hm
  exact hz (bnd.cube hx)

theorem Centered.mod (hi : CubeInj A) (hd : lost A%3=2) (hz : z∈restricted A) :
    mixed A z%3=k := by
  have h := triple_mod A z
  rw [bnd.eqn hz,bnd.hits hi] at h
  unfold Nat.ModEq at h
  have hn := bnd.size
  have hk := bnd.parity
  split at h <;> omega

theorem Centered.not_square (hi : CubeInj A) (hx : x∈A) (hn : x*x≠1) : x*x∉A := by
  intro hh
  have h := bnd.forced hx hn hh bnd.one hn (mul_one _)
  rcases h with h|h
  · have hv : x^3=(1:G)^3 := by rw [pow_succ,sq,h,inv_mul_cancel,one_pow]
    have he := hi (bnd.sub hx) bnd.group.one_mem hv
    exact hn (by rw [he,one_mul])
  exact hn (by rw [show x=1 by simpa using congrArg Inv.inv h.symm,one_mul])

omit bnd in
theorem mixed_as (A : Finset G) (z : G) :
    mixed A z=(A.filter fun x => z∈translate (x*x) A).card := by
  unfold mixed
  simp only [mem_translate_inv,div_eq_mul_inv,mul_comm z]

theorem Centered.total : (∑ z∈restricted A, mixed A z)=A.card^2 := by
  have h (x) (hx : x∈A) : translate (x*x) A⊆restricted A :=
    image_subset_iff.mpr (fun _ hy => bnd.group.mul_mem
      (bnd.group.mul_mem (bnd.sub hx) (bnd.sub hx)) (bnd.sub hy))
  simp_rw [mixed_as]
  rw [←count_both _ _ _ h]
  simp [sq]

end Pressure.Cover

end Directions
