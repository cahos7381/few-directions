/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridShape

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! Recover the axis, orientation, shift and dilation in every equality case. -/

variable {S : Points} {N : ℕ} {F : Form ℤ} {X : ℤ × ℤ → ℤ}

theorem Shape.inj (p : Shape N) {a b : ℤ × ℤ} (hx : p.x a = p.x b)
    (hy : p.y a = p.y b) : a = b := by
  have hx' := flip_inj N p.rx hx
  have hy' := flip_inj N p.ry hy
  unfold horizontal at hx'
  unfold vertical at hy'
  cases h : p.swap <;> simp [pick,h] at hx' hy'
  · exact Prod.ext hx' hy'
  · exact Prod.ext hy' hx'

theorem Shape.trace_eq_of_witness (p : Shape N) (hw : p.Witness S)
    (hs : S.card = 2*count N) : p.trace = S := by
  apply eq_of_subset_of_card_le _ (le_of_eq (hs.trans p.trace_card.symm))
  intro j hj
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
  obtain ⟨i,hi,hx,hy⟩ := hw t ht
  have he : p.point t = i := by
    apply p.inj ((p.x_point t).trans hx.symm)
    rw [p.y_point]
    have := (p.height_bounds ht).2.2
    omega
  rwa [he]

theorem from_axis {K : ℕ} (hK : 0 < K) {a q : ℤ} (hq : q = 1 ∨ q = -1)
    (b : Bool) (hp : Profile S X (vertical b) N)
    (hx : Set.InjOn X ↑S) (hn : 1000 ≤ N) (he : 2*count N ≤ S.card)
    (hS : Inside N S) (hl : ∀ i ∈ S, q*(horizontal b i-a) = (K:ℤ)*X i) :
    ∃ p : Shape N, p.swap = b ∧ p.Witness S := by
  obtain ⟨r,x,hx'⟩ : ∃ (r : Bool) (x : ℤ), ∀ i ∈ S,
      flip N r (horizontal b i) = x+(K:ℤ)*hp.param i := by
    rcases hq with rfl|rfl
    · refine ⟨false,a-K*hp.shift,?_⟩
      intro i hi
      simp only [flip,Profile.param,Bool.false_eq_true,ite_false]
      linear_combination hl i hi
    · refine ⟨true,(N:ℤ)-a-K*hp.shift,?_⟩
      intro i hi
      simp only [flip,Profile.param,ite_true]
      linear_combination hl i hi
  have hs := hp.place hx he hn
  have hy (t : ℤ) (ht : t ∈ parameters N hp.offset) :
      ∃ i ∈ S, flip N r (horizontal b i) = x+K*t ∧
        6*(flip N hp.rev (vertical b i)-hp.offset) = height t := by
    rw [← hp.full hx he] at ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact ⟨i,hi,hx' i hi,hp.eqn i hi⟩
  have hv (t : ℤ) (ht : t ∈ parameters N hp.offset) :
      0 ≤ x+(K:ℤ)*t ∧ x+(K:ℤ)*t ≤ (N:ℤ) := by
    obtain ⟨i,hi,hx'',_⟩ := hy t ht
    rw [← hx'']
    apply flip_bounds
    have := hS i hi
    cases b <;> simp [horizontal,pick] <;> omega
  have hmin := (hv _ hs.ends.2).1
  have hmax := (hv _ hs.ends.1).2
  refine ⟨⟨b,r,hp.rev,K,x,hp.offset,cut (-hp.offset),hK,hs,?_,hmax⟩,rfl,hy⟩
  linarith only [hmin]

theorem parabola_witness (hd : F.delta = 0) (hf : F.disc ≠ 0)
    (hp : F.primitive) (hb : F.bounded (N^16)) (hn : 1000 ≤ N)
    (hl : FewLabels N) (hS : Inside N S) (he : Lies F S) (hs : 2*count N ≤ S.card) :
    ∃ p : Shape N, Axis F p.swap ∧ p.Witness S := by
  have hw : Large N S.card := lt_of_lt_of_le (count_large hn) (Nat.pow_le_pow_left hs 2)
  have hpos := count_pos N
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨f⟩ := Form.frame hd hf
  obtain ⟨a⟩ := f.scale hp (he o ho)
  have c := a.chart (by omega : 2 ≤ N) hb he ho
  by_cases hv : f.v = 0
  · have hu : f.u ≠ 0 := by intro hu;have hh := f.det;simp [hv,hu] at hh
    have hq := Int.eq_one_or_neg_one_of_mul_eq_one
      (show f.u*f.z = 1 by simpa [hv] using f.det)
    obtain ⟨p⟩ := a.y_profile he hS c hu hl hw
    have hh (j : ℤ × ℤ) (hj : j ∈ S) :
        f.u*(horizontal false j-o.1) = (a.g:ℤ)*a.param j := by
      simpa [Frame.t,hv,horizontal,pick,mul_sub] using a.recover (he j hj)
    obtain ⟨q,hq',hq''⟩ := from_axis a.pos hq false p c.inj hn hs hS hh
    refine ⟨q,?_,hq''⟩
    simp [Axis,hq',f.aa,f.bb,f.cc,hv,hu,f.nz]
  obtain ⟨p⟩ := a.x_profile he hS c hv hl hw
  have hu : f.u = 0 := by
    by_contra hu
    obtain ⟨p'⟩ := a.y_profile he hS c hu hl hw
    exact single_axis c.inj hs p p'
  have hq := Int.eq_one_or_neg_one_of_mul_eq_one
    (show f.v*(-f.w) = 1 by simpa [hu] using f.det)
  have hh (j : ℤ × ℤ) (hj : j ∈ S) :
      f.v*(horizontal true j-o.2) = (a.g:ℤ)*a.param j := by
    simpa [Frame.t,hu,horizontal,pick,mul_sub] using a.recover (he j hj)
  obtain ⟨q,hq',hq''⟩ := from_axis a.pos hq true p c.inj hn hs hS hh
  refine ⟨q,?_,hq''⟩
  simp [Axis,hq',f.aa,f.bb,f.cc,hu,hv,f.nz]

end Directions.Grid
