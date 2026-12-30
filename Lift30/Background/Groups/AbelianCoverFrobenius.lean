module

public import Lift30.Background.Groups.AbelianCoverRing

/-!
# The Frobenius test for a prime divisor of the discriminant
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
open MonoidAlgebra
omit [DecidableEq G] in
theorem group_ring_char (l : ℕ) : CharP (MonoidAlgebra (ZMod l) G) l := by
  refine ⟨fun t => ?_⟩
  rw [MonoidAlgebra.natCast_def,single_eq_zero,CharP.cast_eq_zero_iff]

theorem coeff_absent (hl : l.Prime) (hx : ∀ a∈A, a^l≠x) :
    ((2*markers (ZMod l) A-1)^l).coeff x= - (if (1:G)=x then 1 else 0) := by
  let _ : Fact (l.Prime) := ⟨hl⟩
  let _ : CharP (MonoidAlgebra (ZMod l) G) l := group_ring_char l
  have ht : ((markers (ZMod l) A)^l).coeff x=0 := by
    unfold markers
    rw [sum_pow_char l,coeff_sum,sum_apply]
    apply sum_eq_zero
    intro a ha
    rw [←map_pow,of_apply,coeff_single,Finsupp.single_apply,ite_eq_right (hx a ha).symm]
  have h₂ : (2:MonoidAlgebra (ZMod l) G)^l=2 := by
    rw [←frobenius_def,show (2:MonoidAlgebra (ZMod l) G)=1+1 from (one_add_one_eq_two).symm,
      map_add,map_one]
  rw [sub_pow_char,mul_pow,h₂,one_pow,coeff_sub,sub_apply,
    two_mul,coeff_add,add_apply,ht,MonoidAlgebra.one_def,coeff_single,Finsupp.single_apply]
  simp [eq_comm]

theorem Hollow.periodic (f : Hollow A) (hi : SqInj A) (hc : CubeInj A)
    (hl : l.Prime) (hd : l∣8*lost A+1) (hz : z∈restricted A) :
    of (ZMod l) G z*((2*markers (ZMod l) A-1)^l)=(2*markers (ZMod l) A-1)^l := by
  let _ : CharP (MonoidAlgebra (ZMod l) G) l := group_ring_char l
  have h := f.ring_square (ZMod l) hi hc
  rw [(CharP.cast_eq_zero_iff _ l _).mpr hd,add_zero] at h
  have hv := hl.two_le
  have hw (t : MonoidAlgebra (ZMod l) G) : t^l=t^2*t^(l-2) := by
    rw [←pow_add,Nat.add_sub_of_le hv]
  rw [hw,h,←mul_assoc,mul_left_comm (of (ZMod l) G z) 8,markers_invariant _ f.group hz]

theorem Hollow.disc_prime (f : Hollow A) (hi : SqInj A) (hc : CubeInj A)
    (hl : l.Prime) (hd : l∣8*lost A+1) : l=5 := by
  by_contra h5
  let _ : Fact (l.Prime) := ⟨hl⟩
  have ha (x) (hx : x∈A) : x^l≠1 := by
    intro he
    have h1 := orderOf_dvd_iff_pow_eq_one.mpr he
    have h2 := orderOf_dvd_iff_pow_eq_one.mpr (f.exponent hi hc (f.sub hx))
    have hg := Nat.dvd_gcd h1 h2
    have hu : l.Coprime 5 := hl.coprime_iff_not_dvd.mpr
      (fun h => h5 ((Nat.prime_dvd_prime_iff_eq hl (by decide)).mp h))
    rw [hu.gcd_eq_one,Nat.dvd_one,orderOf_eq_one_iff] at hg
    exact f.missing (hg ▸ hx)
  let W := insert 1 (A.image fun x => x^l)
  have hs : W.card≤A.card+1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right card_image_le _)
  have hn := f.size
  have ht := f.index
  have hv := f.depth
  obtain ⟨z,hz,hnz⟩ := exists_mem_notMem_of_card_lt_card
    (show W.card<(restricted A).card by nlinarith)
  rw [show W=insert 1 (A.image fun x => x^l) from rfl,mem_insert,not_or] at hnz
  have hb (x) (hx : x∈A) : x^l≠z := fun he => hnz.2 (mem_image.mpr ⟨x,hx,he⟩)
  have hw := congrArg (fun y => MonoidAlgebra.coeff y z) (f.periodic hi hc hl hd hz)
  rw [of_apply,coeff_single_mul_apply,one_mul,inv_mul_cancel,coeff_absent hl ha,
    coeff_absent hl hb,ite_eq_left rfl,ite_eq_right (Ne.symm hnz.1)] at hw
  exact one_ne_zero (neg_inj.mp hw)

end Pressure.Cover

end Directions
