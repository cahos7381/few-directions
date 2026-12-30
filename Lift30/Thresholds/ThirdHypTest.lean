/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdHypLift
/-!
# Counting the open runs and testing their trace fields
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
namespace Hyperbolic
theorem recurrence (ha : α≠0) (hb : β≠0) (i : ℕ) :
    point α β (i+2)=(β+β⁻¹) • point α β (i+1) - point α β i := by
  apply Complex.ext
  · simp only [point,Complex.sub_re,Complex.smul_re,smul_eq_mul,pow_add,pow_one]
    field_simp
    ring
  simp only [point,Complex.sub_im,Complex.smul_im,smul_eq_mul,pow_add,pow_one]
  field_simp
  ring

theorem chart_exists (ha : α≠0) (hb : β≠0) (hd₀ : β^2≠1) :
    ∃ F : PlaneMap, F 0=0 ∧ F (point α β 0)=1 ∧ F (point α β 1)=Complex.I := by
  let r := β-β⁻¹
  have hr : r≠0 := by
    intro he
    have hz : β=β⁻¹ := sub_eq_zero.mp he
    exact hd₀ (by rw [pow_two];exact (congrArg (β*·) hz).trans (mul_inv_cancel₀ hb))
  have hd : (-β⁻¹/α/r)*(-α/r)-(β*α/r)*(1/α/r)≠0 := by
    rw [show (-β⁻¹/α/r)*(-α/r)-(β*α/r)*(1/α/r)= -(r/(r*r)) by
      have h : r=β-β⁻¹ := rfl
      field_simp
      field_simp at h
      linarith]
    exact neg_ne_zero.mpr (div_ne_zero hr (mul_ne_zero hr hr))
  let F := changeAxes (-β⁻¹/α/r) (β*α/r) (1/α/r) (-α/r) 0 0 hd
  refine ⟨F,by apply Complex.ext <;> simp [F],?_,?_⟩
  · apply Complex.ext
    · simp only [F,changeAxes_re,point,pow_zero,mul_one,add_zero,Complex.one_re]
      field_simp
      have h : r=β-β⁻¹ := rfl
      field_simp at h
      linarith
    simp only [F,changeAxes_im,point,pow_zero,mul_one,add_zero,Complex.one_im]
    field_simp
    ring
  apply Complex.ext
  · simp only [F,changeAxes_re,point,pow_one,add_zero,Complex.I_re]
    field_simp
    ring
  simp only [F,changeAxes_im,point,pow_one,add_zero,Complex.I_im]
  field_simp
  have h : r=β-β⁻¹ := rfl
  field_simp at h
  linarith

theorem over (o : Hyperbolic P α β k d₀) (ht : β+β⁻¹∈K) : Over K P := by
  obtain ⟨F,hF,h₀,h₁⟩ := chart_exists o.scale o.step o.free
  have hf : ∀ x, F.linear x=F x := fun x => by rw [affine_linear F x,hF,add_zero]
  have ha : ∀ i, PointOver K (F.linear (point α β i)) := by
    intro i
    induction i using Nat.twoStepInduction with
    | zero => rw [hf,h₀];simp [PointOver]
    | one => rw [hf,h₁];simp [PointOver]
    | more i ih ih' =>
      rw [recurrence o.scale o.step,map_sub,map_smul]
      exact point_sub (point_smul ht ih') ih
  have hb : ∀ z∈P.image F, PointOver K z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [←hf]
    obtain ⟨i,_,rfl|⟨_,_,rfl⟩⟩ := (o.mem _).mp hx
    · exact ha i
    rw [map_neg]
    simpa using (show PointOver K ((-1:ℝ) • F.linear (point α β i))
      from point_smul (by simp) (ha i))
  have := over_image (of_coordinates hb) F.symm
  rwa [image_affine_symm] at this


variable (o : Hyperbolic P α β k d₀)
include o

theorem upper : (codes P).card+3≤2*P.card := by
  let L := Icc 1 (2*k-3)
  let U := L.image (fun i : ℕ => -wrap (α^2*β^i))
  let V := if d₀ then (Icc 1 (2*k-2)).image (fun i : ℕ => -wrap (-(α^2*β^i))) else ∅
  have hs : codes P⊆U∪V := by
    intro z hz
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hz
    rw [chord_code (o.hyp _ hx) (o.hyp _ hy) hne]
    obtain ⟨i,hi,hx'⟩ := (o.mem _).mp hx
    obtain ⟨j,hj,hy'⟩ := (o.mem _).mp hy
    have hu : i≠j → -wrap (α^2*β^(i+j))∈U := fun h =>
      mem_image.mpr ⟨i+j,mem_Icc.mpr (by omega),rfl⟩
    have hv : d₀=true → 0 < i+j → -wrap (-(α^2*β^(i+j)))∈V := by
      intro h h'
      unfold V
      rw [ite_eq_left h]
      exact mem_image.mpr ⟨i+j,mem_Icc.mpr (by omega),rfl⟩
    have he : (point α β i).re*(point α β j).re=α^2*β^(i+j) := by
      rw [point_re,point_re,pow_add];ring
    rcases hx' with rfl|⟨hd,h₀,rfl⟩ <;> rcases hy' with rfl|⟨hd',h₁,rfl⟩
    · rw [he];exact mem_union_left _ (hu (by rintro rfl;contradiction))
    · rw [Complex.neg_re,mul_neg,he];exact mem_union_right _ (hv hd' (by omega))
    · rw [Complex.neg_re,neg_mul,he];exact mem_union_right _ (hv hd (by omega))
    rw [Complex.neg_re,Complex.neg_re,neg_mul_neg,he]
    exact mem_union_left _ (hu (by rintro rfl;contradiction))
  have hh := (card_le_card hs).trans (card_union_le _ _)
  have hk := o.length
  have hu : U.card≤(Icc 1 (2*k-3)).card := card_image_le
  rw [Nat.card_Icc] at hu
  rw [o.size,copies]
  by_cases he : d₀=true
  · have hv : V.card≤(Icc 1 (2*k-2)).card := by
      unfold V
      rw [ite_eq_left he]
      exact card_image_le
    rw [Nat.card_Icc] at hv
    rw [ite_eq_left he]
    omega
  have hv : V.card=0 := by simp [V,he]
  rw [ite_eq_right he]
  omega

theorem count (ho : Odd P.card) : (codes P).card+3=2*P.card := by
  have h₁ := hyper_lower o.hyp
  have h₂ := o.upper
  have h₃ := (hyper_extremal o.hyp).2
  by_contra hn
  exact (Nat.not_even_iff_odd.mpr ho) (h₃ (by omega)).1

end Hyperbolic

theorem hyperbola (hn : 25≤P.card) (ho : Odd P.card) :
    ((∀ x∈P,Hyp x) ∧ Over K P ∧ (codes P).card+3=2*P.card) ↔
       ∃ α β k d₀, Hyperbolic P α β k d₀ ∧ β+β⁻¹∈K := by
  constructor
  · rintro ⟨hp,hk,hm⟩
    obtain ⟨_,hf⟩ := mul_char (params P∪params P*params P)
    obtain ⟨_,_,_,_,o⟩ := hf.lift hp ho hn hm
    have hh := o.size
    unfold copies at hh
    exact ⟨_,_,_,_,o,o.trace hk (by split at hh <;> omega)⟩
  rintro ⟨_,_,_,_,o,he⟩
  exact ⟨o.hyp,o.over he,o.count ho⟩

end Directions.BandGap.Lift.Drop.Gram.Three
