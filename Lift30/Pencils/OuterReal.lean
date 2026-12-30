/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.OuterThin
/-!
# The three-direction deficit on real parabolas and hyperbolas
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


theorem AddChar.count (o : AddChar (params P∪(params P+params P)) f)
    (hp : ∀ x∈P,Par x) : (products (picture P f)).card=(codes P).card := by
  refine transfer_count f (fun z => f (chart z)) o.unit
    (fun _ hx _ hy he => (hp _ hx).eq (hp _ hy) (o.inject hx hy (congrArg φ he))) ?_ ?_
  · intro z hz q hq h
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp hz
    obtain ⟨v,hv,w,hw,hvw,rfl⟩ := mem_codes.mp hq
    have hs₁ := (hp _ hx).slope (hp _ hy) hxy
    have hs₂ := (hp _ hv).slope (hp _ hw) hvw
    dsimp only at h
    rw [hs₁,hs₂] at h
    have ht := o.sep _ (mem_union_right _ (add_mem_add
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))) _ (mem_union_right _ (add_mem_add
        (mem_image_of_mem _ hv) (mem_image_of_mem _ hw))) (congrArg φ h)
    have he : ∀ x∈P, ∀ y∈P, x≠y → wrap (x.re+y.re)=code (x-y) := by
      intro a ha b hb hn
      rw [←(hp _ ha).slope (hp _ hb) hn]
      exact wrap_chart (code_norm (sub_ne_zero.mpr hn))
        (mt (code_eq_neg_one_iff (sub_ne_zero.mpr hn)).mp
          (show (a-b).re≠0 from sub_ne_zero.mpr ((hp _ ha).re_ne (hp _ hb) hn)))
    rw [←he _ hx _ hy hxy,←he _ hv _ hw hvw,ht]
  intro x hx y hy hne
  rw [(hp _ hx).slope (hp _ hy) hne,o.add]

theorem parabola_all (hn : 9≤P.card) :
    ((∀ x∈P,Par x) ∧ (codes P).card+3=2*P.card) ↔ ∃ α δ, Parabolic P α δ := by
  constructor
  · rintro ⟨hp,hm⟩
    obtain ⟨_,o⟩ := add_char (params P∪(params P+params P))
    obtain ⟨a,g,k,d,h⟩ := spine_all o.thin (by rwa [o.size hp])
      (by rw [o.count hp,o.size hp];exact hm)
    exact o.lift_of_spine hp h
  rintro ⟨_,_,o⟩
  exact ⟨o.curve,o.count (by omega)⟩

open Hyper
theorem MulChar.count (o : MulChar (params P∪params P*params P) f)
    (hp : ∀ x∈P,Hyp x) : (products (picture P f)).card=(codes P).card := by
  refine transfer_count f (fun z => f (chart (-z))) o.unit
    (fun _ hx _ hy => o.equal hp hx hy) ?_ ?_
  · intro z hz q hq h
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp hz
    obtain ⟨v,hv,w,hw,hvw,rfl⟩ := mem_codes.mp hq
    dsimp only at h
    rw [(hp _ hx).slope (hp _ hy) hxy,(hp _ hv).slope (hp _ hw) hvw,
      o.mul _ _ (hp _ hx).re_ne_zero (hp _ hy).re_ne_zero,
      o.mul _ _ (hp _ hv).re_ne_zero (hp _ hw).re_ne_zero] at h
    rw [chord_code (hp _ hx) (hp _ hy) hxy,chord_code (hp _ hv) (hp _ hw) hvw,
      o.relation hp hx hy hv hw h]
  intro x hx y hy hne
  rw [(hp _ hx).slope (hp _ hy) hne,o.mul _ _ (hp _ hx).re_ne_zero (hp _ hy).re_ne_zero]

theorem Hyperbolic.count_all (o : Hyperbolic P α β k d₀) :
    (codes P).card+3=2*P.card := by
  have hm := o.upper
  by_contra he
  have hs := ((hyper_extremal o.hyp).2 (by omega)).2
  have hk := o.length
  obtain ⟨i,hi,h|⟨_,h₁,h⟩⟩ := (o.mem _).mp (hs _ (o.member (by omega : 0<k)))
  · have hv := congrArg Complex.re h
    rw [Complex.neg_re,point_re,point_re,pow_zero,mul_one] at hv
    have hi' : β^i= -1 := mul_left_cancel₀ o.scale (by rw [←hv,mul_neg_one])
    have ht : β^(i+i)=1 := by rw [pow_add,hi'];norm_num
    have hn : i≠0 := by rintro rfl;norm_num at hi'
    exact o.distinct (i:=i+i) (by omega) (by simp [point,ht])
  exact o.distinct h₁ (neg_inj.mp h)

theorem hyperbola_all (hn : 9≤P.card) :
    ((∀ x∈P,Hyp x) ∧ Over K P ∧ (codes P).card+3=2*P.card) ↔
       ∃ α β k d₀, Hyperbolic P α β k d₀ ∧ β+β⁻¹∈K := by
  constructor
  · rintro ⟨hp,hk,hm⟩
    obtain ⟨_,o⟩ := mul_char (params P∪params P*params P)
    obtain ⟨a,g,k,d,h⟩ := spine_all (o.thin hp) (by rwa [o.size hp])
      (by rw [o.count hp,o.size hp];exact hm)
    obtain ⟨_,_,_,_,q⟩ := o.lift_of_spine hp h
    have hh := q.size
    unfold copies at hh
    exact ⟨_,_,_,_,q,q.trace hk (by split at hh <;> omega)⟩
  rintro ⟨_,_,_,_,o,he⟩
  exact ⟨o.hyp,o.over he,o.count_all⟩

end Directions.BandGap.Lift.Drop.Gram.Three
