/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdSpine
/-!
# Transferring a parabolic equality to a single arithmetic progression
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
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ}
local notation "φ" => Corona.phase


def params (P : Finset ℂ) := P.image Complex.re

structure Parabolic (P : Finset ℂ) (α δ : ℝ) : Prop where
  nonzero : δ≠0
  curve : ∀ x∈P, Par x
  mem : ∀ x∈P, ∃ i<P.card, x.re=α+i*δ

theorem picture_unit (P : Finset ℂ) (hu : ∀ x, ‖f x‖=1) : UnitSet (picture P f) := by
  intro z hz
  obtain ⟨_,_,rfl⟩ := mem_image.mp hz
  exact hu _

namespace AddChar
variable (o : AddChar (params P∪(params P+params P)) f)
include o

theorem inject (hx : x∈P) (hy : y∈P) (he : φ (f x.re)=φ (f y.re)) : x.re=y.re :=
  o.sep _ (mem_union_left _ (mem_image_of_mem _ hx))
    _ (mem_union_left _ (mem_image_of_mem _ hy)) he

theorem thin : Thin (picture P f) 2 := by
  refine ⟨picture_unit _ o.unit,by decide,by decide,by decide,?_⟩
  intro x hx y hy he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  rw [o.inject ha hb he]

theorem size (hp : ∀ x∈P,Par x) : (picture P f).card=P.card :=
  card_image_of_injOn fun _ hx _ hy he =>
    (hp _ hx).eq (hp _ hy) (o.inject hx hy (congrArg φ he))

theorem free : AntipodeFree (picture P f) := by
  intro x hx hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,he⟩ := mem_image.mp hy
  have ht := congrArg φ he
  rw [phase_neg (o.unit _)] at ht
  rw [o.inject hb ha ht] at he
  exact unit_ne (o.unit _) (neg_eq_self.mp he.symm)

theorem lift_of_spine {d₀ : Bool} (hp : ∀ x∈P,Par x) (h : Spine (picture P f) a g k d₀) :
    ∃ α δ, Parabolic P α δ := by
  have hk := h.length
  obtain ⟨v,hv⟩ := h.select
  have hd : d₀=false := by
    by_contra! h'
    exact o.free _ ((h.mem _).mpr ⟨1,by omega,.inl rfl⟩)
      ((h.mem _).mpr ⟨1,by omega,.inr ⟨by cases d₀ <;> simp_all,by decide,rfl⟩⟩)
  have hc : P.card=k := by rw [←o.size hp,h.size,copies,hd];rfl
  have h₀ := hv 0 (by omega)
  have h₁ := hv 1 (by omega)
  let δ := (v 1).re-(v 0).re
  have hg : δ≠0 := by
    intro e
    have hh := h₁.2
    rw [sub_eq_zero.mp e,h₀.2,pow_zero,mul_one] at hh
    exact h.free 1 one_pos (mul_left_cancel₀ (unit_ne h.anchor)
      (hh.symm.trans (mul_one _).symm))
  have hh : ∀ i<k, (v i).re=(v 0).re+i*δ := by
    intro i
    induction i with
    | zero => intro _;simp
    | succ i ih =>
      intro hi
      have hi' := hv i (by omega)
      have hj := hv _ hi
      have ht : (v (i+1)).re+(v 0).re=(v i).re+(v 1).re := by
        apply o.sep _ (mem_union_right _ (add_mem_add (mem_image_of_mem _ hj.1)
          (mem_image_of_mem _ h₀.1))) _ (mem_union_right _ (add_mem_add
            (mem_image_of_mem _ hi'.1) (mem_image_of_mem _ h₁.1)))
        rw [o.add,o.add,hj.2,hi'.2,h₀.2,h₁.2]
        congr 1
        ring
      rw [ih (by omega)] at ht
      push_cast
      unfold δ at *
      linarith
  refine ⟨(v 0).re,δ,hg,hp,?_⟩
  intro x hx
  obtain ⟨i,hi,he|⟨h',_⟩⟩ := (h.mem _).mp (mem_image_of_mem (fun x => f x.re) hx)
  · exact ⟨i,by omega,(o.inject hx (hv i hi).1
      (congrArg φ (he.trans (hv i hi).2.symm))).trans (hh i hi)⟩
  simp [hd] at h'

theorem lift (hp : ∀ x∈P,Par x) (ho : Odd P.card) (hn : 25≤P.card)
    (hm : (codes P).card+3=2*P.card) : ∃ α δ, Parabolic P α δ := by
  have hs := transfer (P:=P) f (fun z => f (chart z)) o.unit (by
    intro x hx y hy hne
    rw [(hp _ hx).slope (hp _ hy) hne,o.add])
  obtain ⟨a,g,k,d,h⟩ := spine_of_picture o.thin hn ho hm (o.size hp)
    ((card_le_card hs).trans card_image_le)
  exact o.lift_of_spine hp h

end AddChar

namespace Parabolic
variable (o : Parabolic P α δ)
include o

theorem general : General P := by
  intro x hx y hy z hz hxy hxz hyz hc
  have ht := congrArg chart ((collinear_iff_code hxy hxz).mp hc)
  rw [(o.curve _ hy).slope (o.curve _ hx) hxy.symm,
    (o.curve _ hz).slope (o.curve _ hx) hxz.symm] at ht
  exact hyz ((o.curve _ hy).eq (o.curve _ hz) (add_right_cancel ht))

theorem over (K : IntermediateField ℚ ℝ) : Over K P := by
  have hδ := o.nonzero
  let F := changeAxes (1/δ) 0 (-(2*α)/δ^2) (1/δ^2) (-α/δ) (α^2/δ^2)
    (by simp [hδ])
  have he : ∀ z∈P.image F, PointOver K z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨i,_,hi⟩ := o.mem _ hx
    have hr : (F x).re=i := by
      simp only [F,changeAxes_re,hi]
      field_simp
      ring
    have hm : (F x).im=(i:ℝ)^2 := by
      simp only [F,changeAxes_im,(show x.im=x.re^2 from o.curve _ hx),hi]
      field_simp
      ring
    exact ⟨by rw [hr];simp,by rw [hm,pow_two];exact K.mul_mem (K.natCast_mem i) (K.natCast_mem i)⟩
  have h := over_image (of_coordinates he) F.symm
  rwa [image_affine_symm] at h

theorem count (hn : 2≤P.card) : (codes P).card+3=2*P.card := by
  let V := (Icc 1 (2*P.card-3)).image (fun i : ℕ => wrap (2*α+i*δ))
  have hs : codes P⊆V := by
    intro z hz
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hz
    have hp := o.curve _ hx
    have hq := o.curve _ hy
    obtain ⟨i,hi,h₁⟩ := o.mem _ hx
    obtain ⟨j,hj,h₂⟩ := o.mem _ hy
    have hd : i≠j := by rintro rfl;exact hp.re_ne hq hne (h₁.trans h₂.symm)
    have he := wrap_chart (code_norm (sub_ne_zero.mpr hne))
      (mt (code_eq_neg_one_iff (sub_ne_zero.mpr hne)).mp
        (show (x-y).re≠0 from sub_ne_zero.mpr (hp.re_ne hq hne)))
    refine mem_image.mpr ⟨i+j,mem_Icc.mpr (by omega),?_⟩
    rw [hp.slope hq hne,h₁,h₂] at he
    rw [←he]
    congr 1
    push_cast
    ring
  have h := (card_le_card hs).trans card_image_le
  rw [Nat.card_Icc] at h
  have := para_lower o.curve
  omega

end Parabolic

theorem parabola (hn : 25≤P.card) (ho : Odd P.card) :
    ((∀ x∈P,Par x) ∧ (codes P).card+3=2*P.card) ↔ ∃ α δ, Parabolic P α δ := by
  constructor
  · rintro ⟨hp,hm⟩
    obtain ⟨_,hf⟩ := add_char (params P∪(params P+params P))
    exact hf.lift hp ho hn hm
  rintro ⟨_,_,o⟩
  exact ⟨o.curve,o.count (by omega)⟩

end Directions.BandGap.Lift.Drop.Gram.Three
