/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdHyp
/-!
# Reading a signed geometric run from its angular image
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


open Hyper

theorem MulChar.lift_of_spine (o : MulChar (params P∪params P*params P) f)
    (hp : ∀ x∈P,Hyp x) (h : Spine (picture P f) a g k d₀) :
    ∃ α β k d₀, Hyperbolic P α β k d₀ := by
  have hk := h.length
  obtain ⟨v,hv⟩ := h.select
  have h₀ := hv 0 (by omega)
  have h₁ := hv 1 (by omega)
  let α := (v 0).re
  let β := (v 1).re/α
  have ha : α≠0 := (hp _ h₀.1).re_ne_zero
  have hb : β≠0 := div_ne_zero (hp _ h₁.1).re_ne_zero ha
  have hh : ∀ i<k, (v i).re=α*β^i := by
    intro i
    induction i with
    | zero => intro _;rw [pow_zero,mul_one]
    | succ i ih =>
      intro hi
      have hi' := hv i (by omega)
      have hj := hv _ hi
      have ht := o.relation hp hj.1 h₀.1 hi'.1 h₁.1 (by
        rw [hj.2,hi'.2,h₀.2,h₁.2]
        ring)
      rw [ih (by omega)] at ht
      apply mul_right_cancel₀ ha
      change (v (i+1)).re*(v 0).re=_
      rw [ht,pow_succ,←mul_assoc,mul_assoc (α*β^i),show β*α=(v 1).re from div_mul_cancel₀ _ ha]
  have hv' : ∀ i<k, v i=point α β i :=
    fun _ hi => (hp _ (hv _ hi).1).eq (hyp_point ha hb _) (hh _ hi)
  refine ⟨α,β,k,d₀,ha,hb,o.separate hp h h₀.1 h₀.2 h₁.2,hk,
    (o.size hp).symm.trans h.size,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨i,hi,he|⟨hd,hi',he⟩⟩ := (h.mem _).mp (mem_image_of_mem (fun x => f x.re) hz)
    · exact ⟨i,hi,.inl ((o.equal hp hz (hv _ hi).1 (he.trans (hv _ hi).2.symm)).trans
        (hv' _ hi))⟩
    have ht := o.opposite hp hz (hv _ hi).1 (by rw [(hv _ hi).2];exact he)
    exact ⟨i,hi,.inr ⟨hd,hi',ht.trans (congrArg Neg.neg (hv' _ hi))⟩⟩
  rintro ⟨i,hi,rfl|⟨hd,hi',rfl⟩⟩
  · exact hv' _ hi ▸ (hv _ hi).1
  obtain ⟨x,hx,he⟩ := mem_image.mp ((h.mem _).mpr ⟨i,hi,.inr ⟨hd,hi',rfl⟩⟩)
  have ht := o.opposite hp hx (hv _ hi).1 (by rw [(hv _ hi).2];exact he)
  rwa [ht,hv' _ hi] at hx

theorem MulChar.lift (o : MulChar (params P∪params P*params P) f)
    (hp : ∀ x∈P,Hyp x) (ho : Odd P.card) (hn : 25≤P.card)
    (hm : (codes P).card+3=2*P.card) : ∃ α β k d₀, Hyperbolic P α β k d₀ := by
  obtain ⟨a,g,k,d,h⟩ := spine_of_picture (o.thin hp) hn ho hm (o.size hp)
    ((card_le_card (o.upper hp)).trans card_image_le)
  exact o.lift_of_spine hp h

namespace Hyperbolic
variable (o : Hyperbolic P α β k d₀)
include o

theorem hyp : ∀ x∈P, Hyp x := by
  intro x hx
  obtain ⟨i,_,rfl|⟨_,_,rfl⟩⟩ := (o.mem _).mp hx
  · exact hyp_point o.scale o.step i
  exact (hyp_point o.scale o.step i).neg

theorem general : General P := Hyper.general o.hyp

theorem member (hi : i<k) : point α β i∈P := (o.mem _).mpr ⟨i,hi,.inl rfl⟩

theorem distinct (hi : 0 < i) : point α β 0≠point α β i := by
  intro h
  have he := congrArg Complex.re h
  rw [point_re,point_re,pow_zero] at he
  have hf := mul_left_cancel₀ o.scale he
  have ht : (β^2)^i=1 := by rw [←pow_mul,mul_comm,pow_mul,←hf,one_pow]
  have hb := o.step
  have hp : 0<β^2 := sq_pos_of_ne_zero hb
  rcases lt_or_gt_of_ne o.free with h|h
  · exact (pow_lt_one₀ hp.le h hi.ne').ne ht
  exact (one_lt_pow₀ h hi.ne').ne ht.symm

theorem trace (ho : Over K P) (hk : 5≤k) : β+β⁻¹∈K := by
  let F := AffineEquiv.refl ℝ ℂ
  let c := α^2*β
  have hf : P.image F=P := by simp [F]
  have hx : ∀ i : ℕ, i+1<k → -wrap (c*β^i)∈codes (P.image F) := by
    intro i hi
    have hn := o.distinct (Nat.succ_pos i)
    have hy := code_sub_mem (o.member (by omega : 0<k)) (o.member hi) hn
    rw [chord_code (o.hyp _ (o.member (by omega))) (o.hyp _ (o.member hi)) hn,
      point_re,point_re] at hy
    rwa [hf,show c*β^i=α*β^0*(α*β^(i+1)) by unfold c;ring]
  obtain ⟨t,ht,he⟩ := ho.cross F (hx 0 (by omega)) (hx 1 (by omega))
    (hx 2 (by omega)) (hx 3 (by omega))
  rw [projected_ratio] at he
  have hc : c≠0 := mul_ne_zero (pow_ne_zero 2 o.scale) o.step
  have hβ : β≠1 := fun h => o.free (by rw [h,one_pow])
  have hm := ratio_progression (Complex.ofReal_ne_zero.mpr hc) (Complex.ofReal_ne_zero.mpr o.step)
    (show (β:ℂ)≠1 by exact_mod_cast hβ)
  push_cast at he
  rw [pow_zero,mul_one,pow_one,mul_comm (c:ℂ) _,mul_comm (c:ℂ) _,mul_comm (c:ℂ) _,hm] at he
  have h : t=2+(β+β⁻¹) := by exact_mod_cast he
  rw [show β+β⁻¹=t-2 by linarith]
  exact K.sub_mem ht (by norm_num)

end Hyperbolic

end Directions.BandGap.Lift.Drop.Gram.Three
