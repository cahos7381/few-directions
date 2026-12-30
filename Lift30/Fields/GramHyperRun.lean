/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.GramHyperLog
/-!
# Signed finite runs on the standard hyperbola
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Hyper

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

variable {α β γ δ : ℝ} {X₀ Y₀ D : Finset ℝ}


def point (α β : ℝ) (i : ℕ) : ℂ := ⟨α*β^i,(α*β^i)⁻¹⟩

theorem point_re (α β : ℝ) (i : ℕ) : (point α β i).re=α*β^i := rfl

theorem point_pos (ha : 0<α) (hb : 1<β) (i : ℕ) : 0<(point α β i).re :=
  mul_pos ha (pow_pos (by linarith : 0<β) i)

theorem point_hyp (ha : 0<α) (hb : 1<β) (i : ℕ) : Hyp (point α β i) :=
  mul_inv_cancel₀ (point_pos ha hb i).ne'

structure Run (P : Finset ℂ) (α β : ℝ) (k : ℕ) : Prop where
  scale : 0<α
  step : 1<β
  mem : ∀ x, x∈P ↔ ∃ i<k, x=point α β i ∨ x= -point α β i

theorem extract (ha : ∀ x∈P, Hyp x) (hm : (codes P).card+4=2*P.card) :
    ∃ α β k, Run P α β k := by
  have hs := ((hyper_extremal ha).2 hm.le).2
  have hp : ∀ r∈(pos P).image Complex.re, 0<r := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact (mem_filter.mp hx).2
  obtain ⟨α,β,hα,hβ,he⟩ := progression hp (product_small ha hs hm)
  let k := ((pos P).image Complex.re).card
  have hf : ∀ i, i<k → point α β i∈P := by
    intro i hi
    have hx : α*β^i∈(pos P).image Complex.re := by
      rw [he];exact mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
    obtain ⟨x,hx,hx'⟩ := mem_image.mp hx
    have hv := (mem_filter.mp hx).1
    have hh := (ha x hv).eq (point_hyp hα hβ i) hx'
    rwa [←hh]
  have hv : ∀ x∈P, 0<x.re → ∃ i<k, x=point α β i := by
    intro x hx hx'
    have ht : x.re∈(pos P).image Complex.re := mem_image_of_mem _ (mem_filter.mpr ⟨hx,hx'⟩)
    rw [he] at ht
    obtain ⟨i,hi,hi'⟩ := mem_image.mp ht
    exact ⟨_,mem_range.mp hi,(ha _ hx).eq (point_hyp hα hβ i) hi'.symm⟩
  refine ⟨α,β,k,hα,hβ,?_⟩
  intro x
  constructor
  · intro hx
    by_cases hx' : 0<x.re
    · obtain ⟨i,hi,ht⟩ := hv x hx hx'
      exact ⟨i,hi,.inl ht⟩
    have hn := (le_of_not_gt hx').lt_of_ne (ha _ hx).re_ne_zero
    obtain ⟨i,hi,ht⟩ := hv (-x) (hs _ hx) (by simpa using hn)
    exact ⟨i,hi,.inr (neg_eq_iff_eq_neg.mp ht)⟩
  rintro ⟨i,hi,rfl|rfl⟩
  · exact hf i hi
  exact hs _ (hf i hi)

theorem chord_code (hx : Hyp x) (hy : Hyp y) (hne : x≠y) :
    code (x-y) = -wrap (x.re*y.re) := by
  have h : ((x-y)*Complex.I).re≠0 := by
    rw [Complex.mul_I_re,neg_ne_zero,Complex.sub_im]
    exact sub_ne_zero.mpr (mt (hx.eq_of_im hy) hne)
  have he := wrap_chart (code_norm (show (x-y)*Complex.I≠0
    from fun e => h (by rw [e];rfl)))
    (mt (code_eq_neg_one_iff (show (x-y)*Complex.I≠0
      from fun e => h (by rw [e];rfl))).mp h)
  rw [code_mul,code_unit Complex.norm_I,Complex.I_sq,mul_neg_one,hx.slope hy hne] at he
  rw [he,neg_neg]

theorem general (ha : ∀ x∈P, Hyp x) : General P := by
  intro x hx y hy z hz hxy hxz hyz hc
  have he := (collinear_iff_code hxy hxz).mp hc
  have ht := congrArg (fun z => chart (-z)) he
  simp only [(ha _ hy).slope (ha _ hx) hxy.symm,(ha _ hz).slope (ha _ hx) hxz.symm] at ht
  exact hyz ((ha _ hy).eq (ha _ hz) (mul_right_cancel₀ (ha _ hx).re_ne_zero ht))

namespace Run

variable (o : Run P α β k)
include o

theorem hyp : ∀ x∈P, Hyp x := by
  intro x hx
  obtain ⟨i,_,rfl|rfl⟩ := (o.mem _).mp hx
  · exact point_hyp o.scale o.step i
  exact (point_hyp o.scale o.step i).neg

theorem positive (hi : i<k) : point α β i∈P := (o.mem _).mpr ⟨i,hi,.inl rfl⟩

theorem negative (hi : i<k) : -point α β i∈P := (o.mem _).mpr ⟨i,hi,.inr rfl⟩

theorem symmetric : Symmetric P := by
  intro x hx
  obtain ⟨i,hi,rfl|rfl⟩ := (o.mem _).mp hx
  · exact o.negative hi
  simpa using o.positive hi

theorem size : P.card=2*k := by
  have he : (pos P).image Complex.re=stepSet α β k := by
    ext t
    constructor
    · intro ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      obtain ⟨i,hi,rfl|rfl⟩ := (o.mem _).mp hx
      · exact mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
      rw [Complex.neg_re] at hp
      exact ((neg_neg_of_pos (point_pos o.scale o.step i)).not_gt hp).elim
    intro ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨o.positive (mem_range.mp hi),point_pos o.scale o.step i⟩,rfl⟩
  have hi : Set.InjOn Complex.re ↑(pos P) := fun _ hx _ hy =>
    (o.hyp _ (mem_filter.mp hx).1).eq (o.hyp _ (mem_filter.mp hy).1)
  have hf : Function.Injective (fun i : ℕ => α*β^i) :=
    fun _ _ h => (pow_right_strictMono₀ o.step).injective (mul_left_cancel₀ o.scale.ne' h)
  have := congrArg Finset.card he
  rw [stepSet,card_image_of_injOn hi,card_image_of_injective _ hf,card_range] at this
  rw [←size_pos o.hyp o.symmetric,this]

end Run

end Directions.BandGap.Lift.Drop.Gram.Hyper
