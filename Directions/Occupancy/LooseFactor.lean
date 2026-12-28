module

public import Directions.Occupancy.LookConic
public import Directions.Occupancy.STRich

/-!
# A quadratic sharing three distinct zeros with a line
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Loose

open Corners Directions.ST Grid

variable {P T A : Finset ℂ} {q r : Coeff} {x y z l : ℂ}

/-- A nonvertical line in slope-intercept form. -/
def secant (x y : ℂ) : ℂ :=
  let m := (y.im-x.im)/(y.re-x.re)
  ⟨m,m*x.re-x.im⟩

theorem first_hit (x y : ℂ) : Hit (secant x y) x := by simp [Hit,ST.val,secant]

theorem secant_iff (hne : x.re ≠ y.re) : Hit (secant x y) z ↔ turn x y z = 0 := by
  have hn := sub_ne_zero.mpr hne.symm
  simp only [Hit,ST.val,secant,turn,det,sub_re,sub_im]
  field_simp
  constructor <;> intro h <;> linarith

theorem last_hit (hne : x.re ≠ y.re) : Hit (secant x y) y := by
  rw [secant_iff hne]
  simp [turn,det,mul_comm]

theorem line_size (hg : General A) (hh : ∀ p ∈ A, Hit l p) : A.card ≤ 2 :=
  hg.line_card (a := l.re) (b := -1) (c := -l.im) (Or.inr (by norm_num))
    (fun p hp => by have h := hh _ hp;unfold Hit ST.val at h;linarith)

theorem line_triple (hi : Set.InjOn re ↑T) (hg : ¬General T) :
    ∃ l : ℂ, 2 < (T.filter (Hit l)).card := by
  unfold General at hg
  push Not at hg
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,h⟩ := hg
  have hn : x.re ≠ y.re := fun e => hxy (hi hx hy e)
  refine ⟨secant x y,two_lt_card.mpr ⟨x,mem_filter.mpr ⟨hx,first_hit ..⟩,
    y,mem_filter.mpr ⟨hy,last_hit hn⟩,z,mem_filter.mpr ⟨hz,?_⟩,hxy,hxz,hyz⟩⟩
  exact (secant_iff hn).mpr ((collinear_iff_turn hxy hxz).mp h)

def residual (q : Coeff) (l : ℂ) (p : ℂ) :=
  (q 1+q 2*l.re)*p.re + q 2*p.im + (q 4-q 2*l.im)

theorem factor (ht : ∀ p ∈ T, eval p q = 0) (hl : 2 < (T.filter (Hit l)).card) :
    ∀ p, eval p q = (p.im-ST.val l p.re)*residual q l p := by
  let a := q 0 + q 1*l.re + q 2*l.re^2
  let b := q 3 + q 4*l.re - q 1*l.im - 2*q 2*l.re*l.im
  let c := q 5 - q 4*l.im + q 2*l.im^2
  have h (p : ℂ) : eval p q = (p.im-ST.val l p.re)*residual q l p + (a*p.re^2+b*p.re+c) := by
    change quadValue _ _ _ _ _ _ _ = _
    unfold quadValue ST.val residual a b c
    ring
  have he (p) (hp : p ∈ T.filter (Hit l)) : a*p.re^2+b*p.re+c = 0 := by
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    have hh := h p
    rw [ht _ hp,show ST.val l p.re = p.im from hp',sub_self,zero_mul,zero_add] at hh
    exact hh.symm
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hl
  have hn : ∀ x ∈ T.filter (Hit l), ∀ y ∈ T.filter (Hit l), x ≠ y → x.re ≠ y.re :=
    fun _ hx _ hy he e => he (hit_ext (mem_filter.mp hx).2 (mem_filter.mp hy).2 e)
  obtain ⟨ha,hb,hc⟩ := quadratic_vanish (hn _ hx _ hy hxy) (hn _ hx _ hz hxz)
    (hn _ hy _ hz hyz) (he _ hx) (he _ hy) (he _ hz)
  intro p
  rw [h,ha,hb,hc]
  ring

theorem off_line (hq : q ≠ 0) (ht : ∀ p ∈ T, eval p q = 0)
    (hl : 2 < (T.filter (Hit l)).card) (hg : General A) (ha : ∀ p ∈ A, eval p q = 0)
    (ho : ∀ p ∈ A, ¬Hit l p) : A.card ≤ 2 := by
  have he (p) (hp : p ∈ A) : residual q l p = 0 := by
    have h := ha _ hp
    rw [factor ht hl] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm (ho _ hp)))
  by_cases hn : q 1+q 2*l.re ≠ 0 ∨ q 2 ≠ 0
  · exact hg.line_card hn he
  push Not at hn
  by_contra! h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have hh := he x hx
  have hu : q 1 = 0 := by simpa [hn.2] using hn.1
  simp [residual,hu,hn.2] at hh
  have hz (z : ℂ) : eval z q = 0 := by
    rw [factor ht hl]
    simp [residual,hu,hn.2,hh]
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := quadValue_zero (a := q 0) (b := q 1) (c := q 2)
    (d := q 3) (e := q 4) (f := q 5) hz
  exact hq (by funext i;fin_cases i <;> simp [ha,hb,hc,hd,he,hf])

theorem four (hi : Set.InjOn re ↑T) (ht : ∀ p ∈ T, eval p q = 0)
    (hq : q ≠ 0) (hg : ¬General T) (ha : General A) (he : ∀ p ∈ A, eval p q = 0) :
    A.card ≤ 4 := by
  obtain ⟨l,hl⟩ := line_triple hi hg
  have h₁ := line_size (ha.mono (filter_subset (Hit l) A)) (l := l) (fun _ hx => (mem_filter.mp hx).2)
  have h₂ := off_line hq ht hl (ha.mono (filter_subset (fun p => ¬Hit l p) A))
    (fun _ hx => he _ (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
  have := card_filter_add_card_filter_not (s := A) (Hit l)
  omega

theorem bounded (hi : Set.InjOn re ↑T) (ht : ∀ p ∈ T, eval p q = 0)
    (hr : r ≠ 0) (hs : ∀ p ∈ T, eval p r = 0)
    (ha : General A) (hc : 3 ≤ A.card)
    (he : ∀ p ∈ A, eval p r = 0) (hn : ∀ p ∈ A, eval p q ≠ 0) : T.card ≤ 4 := by
  by_cases hg : General T
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
    exact limit hg ht (Subset.refl _) (on_conic.mpr ⟨r,hr,fun y hy =>
      (mem_insert.mp hy).elim (fun hy => hy ▸ he x hx) (fun hh => hs y hh)⟩) (hn _ hx)
  obtain ⟨l,hl⟩ := line_triple hi hg
  have hh (p) (hp : p ∈ A) : ¬Hit l p := by
    intro he
    apply hn p hp
    rw [factor ht hl,show ST.val l p.re = p.im from he,sub_self,zero_mul]
  have := off_line hr hs hl ha he hh
  omega

end Loose

end Directions
