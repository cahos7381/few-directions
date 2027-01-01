/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Mixed.MixedFrame

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace SpokeTriple

variable (Q : SpokeTriple) (ht : Q.T = 1) (hb : Q.B = {1})

include ht hb

/-- If the middle ray is a singleton, no noninitial radius can fall below r.
Here the third ray may have arbitrarily many points. -/
theorem low_radius {x : ℝ} (hx : x ∈ Q.A) (hl : 1 < x) : Q.r ≤ x := by
  by_contra! hh
  have hp := zero_lt_one.trans hl
  have hs : code (x • Q.x + (1:ℝ) • Q.z) ∈ Q.D := by
    simpa only [ht,one_smul] using (Q.cross _ hx _ Q.right).1
  obtain ⟨u,hu,v,hv,he⟩ := Q.sum_right hp hs (by rwa [one_mul])
  rw [hb,mem_singleton] at hv
  rw [hv,div_one,one_mul,div_eq_iff Q.pa.ne',sub_eq_iff_eq_add,div_eq_iff hp.ne'] at he
  have hr : Q.a + 1 < Q.r := by
    have h := le_mul_of_one_le_left Q.pa.le (Q.upper _ hu)
    rw [he]
    exact lt_of_le_of_lt (add_le_add_left h _) (lt_mul_of_one_lt_right
      (by linarith [Q.pa]) hl)
  let M := Q.F.max' ⟨1,Q.right⟩
  have hm : M ∈ Q.F := max'_mem _ _
  have hm₁ := Q.upper _ hm
  have hs' : code ((1:ℝ) • Q.x + M • Q.z) ∈ Q.D := by
    simpa only [ht,one_smul] using (Q.cross _ Q.left _ hm).1
  obtain ⟨y,hy,z,hz,hf⟩ := Q.sum_right zero_lt_one hs'
    (lt_of_lt_of_le (hl.trans hh) (le_mul_of_one_le_left Q.pr.le hm₁))
  rw [hb,mem_singleton] at hz
  rw [hz,div_one,div_one,div_eq_iff Q.pa.ne'] at hf
  have hy' : y ≤ M := Q.F.le_max' _ hy
  nlinarith [mul_lt_mul_of_pos_left hr (zero_lt_one.trans_le hm₁),
    mul_le_mul_of_nonneg_right hy' Q.pa.le]

theorem upper_image {x : ℝ} (hx : x ∈ Q.A) (hl : Q.r < x) :
    (x-Q.r)/Q.a ∈ Q.A := by
  have hs : code (x • Q.x + (1:ℝ) • Q.z) ∈ Q.D := by
    simpa only [ht,one_smul] using (Q.cross _ hx _ Q.right).1
  obtain ⟨u,hu,v,hv,he⟩ := Q.sum_left zero_lt_one hs (by rwa [one_mul])
  rw [hb,mem_singleton] at hv
  rw [hv,div_one,div_one] at he
  rwa [he]

theorem upper_rank {x : ℝ} (hx : x ∈ Q.A) (hl : Q.r < x) :
    idx Q.A ((x-Q.r)/Q.a) ≤ idx Q.A x := by
  have hr : revIdx Q.A x ≤ revIdx Q.A ((x-Q.r)/Q.a) := by
    refine card_le_card_of_injOn (fun y => (y-Q.r)/Q.a) ?_ ?_
    · intro y hy
      obtain ⟨hy,hxy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨Q.upper_image ht hb hy (hl.trans hxy),
        div_lt_div_of_pos_right (sub_lt_sub_right hxy _) Q.pa⟩
    intro y _ z _ he
    have hh : y-Q.r = z-Q.r := (div_left_inj₀ Q.pa.ne').mp he
    linarith
  have := idx_add hx
  have := idx_add (Q.upper_image ht hb hx hl)
  omega

end SpokeTriple


namespace IndexedSpokes.Span

theorem long_initial {C : IndexedSpokes} {l : ℤ} {m : List ℕ} {f : Bool}
    (W : C.Span l m f) (ht : C.T = 1) (hl : 3 ≤ m.length) (hd : n m 1 = 1)
    (b : ℕ) (hb : 2 ≤ b) (hb' : b < n m 0) :
    let r := -(C.chartPt l 2 0).re
    let a := (C.chartPt l 2 0).im
    let x := (C.chartPt l 0 b).re
    x=r ∨ (∃ c, c < b ∧ x=r+a*(C.chartPt l 0 c).re) ∨ (a≠1 ∧ x=r/(1-a)) := by
  have hs := hl.trans W.len
  let Q := C.triple hs l
  have h₁ : C.d (l+1) = 1 := by
    have he := W.eq 1 (by omega) (.inl (by decide))
    simpa only [Nat.cast_one] using he.symm.trans hd
  have hB : Q.B = {1} := by
    change C.B (l+1) = _
    ext t
    rw [C.mem_B,C.M_of_d_eq_one h₁,mul_one,C.A_of_d_eq_one h₁]
  have hr : -(C.chartPt l 2 0).re = Q.r := by
    rw [C.chartPt_zero]
    change -(det (C.p (l+(2:ℕ))) (C.p (l+1)) / det (C.p l) (C.p (l+1))) = _
    rw [Nat.cast_ofNat,det_swap (C.p (l+1)),neg_div,neg_neg]
    rfl
  have ha : (C.chartPt l 2 0).im = Q.a := by
    rw [C.chartPt_zero]
    change det (C.p l) (C.p (l+(2:ℕ))) / det (C.p l) (C.p (l+1)) =
      det (C.p l) (C.p (l+2)) / det (C.p l) (C.p (l+1)) / C.M (l+1)
    rw [Nat.cast_ofNat,C.M_of_d_eq_one h₁,div_one]
  dsimp only
  simp only [hr,ha,C.chartPt_re]
  have hcard : b < (C.A l).card := by
    simpa only [Nat.cast_zero,add_zero,d] using W.radius (by omega) hb'
  have hx := value_mem hcard
  have hp : 1 < value (C.A l) b := by
    rw [← C.value_zero l]
    exact value_lt (by omega) hcard
  rcases (Q.low_radius ht hB hx hp).eq_or_lt with he|he
  · exact .inl he.symm
  have hq := Q.upper_image ht hB hx he
  have hi : idx Q.A ((value (C.A l) b-Q.r)/Q.a) ≤ b :=
    (Q.upper_rank ht hB hx he).trans_eq (value_idx hcard)
  right
  rcases hi.eq_or_lt with e|e
  · have hf : value (C.A l) b = (value (C.A l) b-Q.r)/Q.a := by
      exact idx_inj hx hq ((value_idx hcard).trans e.symm)
    rw [eq_div_iff Q.pa.ne'] at hf
    have hh : Q.a ≠ 1 := by
      intro hu
      rw [hu,mul_one] at hf
      linarith [Q.pr]
    exact .inr ⟨hh,(eq_div_iff (sub_ne_zero.mpr hh.symm)).mpr (by linarith)⟩
  left
  refine ⟨_,e,?_⟩
  change value (C.A l) b = Q.r + Q.a * value Q.A _
  rw [idx_value hq,mul_div_cancel₀ _ Q.pa.ne']
  ring

end IndexedSpokes.Span

end Directions.Critical
