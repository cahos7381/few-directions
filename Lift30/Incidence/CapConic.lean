/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapLine
public import Directions.Occupancy.Concurrency
public import Directions.Occupancy.ConicPull

/-!
# A conic with more than twice the line bound is in general position
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift



namespace LineBound

variable {P X : Finset ℂ} {B : ℕ}

theorem image_affine (h : LineBound P B) (F : PlaneMap) : LineBound (P.image F) B := by
  intro Y hs hc
  rw [← card_image_of_injective Y F.symm.injective]
  obtain ⟨p,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hc
  apply h.by_diff (p:=F.symm p) (v:=F.symm.linear v)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hs hy)
    rwa [F.symm_apply_apply]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨s,hs⟩ := hv _ hy
  have he : y = s • v + p := hs
  exact ⟨s,by rw [affine_sub,he,add_sub_cancel_right,map_smul]⟩

theorem line_card (h : LineBound P B) {a b c : ℝ} (hn : a ≠ 0 ∨ b ≠ 0)
    (he : ∀ z ∈ P, a*z.re+b*z.im+c = 0) : P.card ≤ B := by
  rcases eq_empty_or_nonempty P with hp|⟨p,hp⟩
  · simp [hp]
  apply h.by_diff (Subset.refl _) (p:=p) (v:=⟨-b,a⟩)
  intro x hx
  have hu := he x hx
  have hv := he p hp
  rcases hn with ha|hb
  · refine ⟨(x.im-p.im)/a,Complex.ext ?_ ?_⟩
    · simp only [sub_re,smul_re,smul_eq_mul]
      field_simp
      linarith
    simp [ha]
  refine ⟨-(x.re-p.re)/b,Complex.ext ?_ ?_⟩
  · simp [hb]
  simp only [sub_im,smul_im,smul_eq_mul]
  field_simp
  linarith

theorem two_lines_card (h : LineBound P B) {a b c d e f : ℝ}
    (h₁ : a ≠ 0 ∨ b ≠ 0) (h₂ : d ≠ 0 ∨ e ≠ 0)
    (he : ∀ z ∈ P, a*z.re+b*z.im+c = 0 ∨ d*z.re+e*z.im+f = 0) :
    P.card ≤ 2*B := by
  let R (z : ℂ) := a*z.re+b*z.im+c = 0
  have hl := (h.mono (filter_subset R P)).line_card (c:=c) h₁
    (fun _ hx => (mem_filter.mp hx).2)
  have hr := (h.mono (filter_subset (fun z => ¬R z) P)).line_card (c:=f) h₂
    (fun z hz => (he z (mem_filter.mp hz).1).resolve_left (mem_filter.mp hz).2)
  rw [← card_filter_add_card_filter_not R,two_mul]
  exact Nat.add_le_add hl hr

private theorem horizontal (h : LineBound P B) (hc : OnConic P)
    {x y z : ℂ} (ho : 0 ∈ P) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hi : x.im = 0) (hj : y.im = 0) (hk : z.im ≠ 0)
    (hx' : x ≠ 0) (hy' : y ≠ 0) (hne : x ≠ y) : P.card ≤ 2*B := by
  obtain ⟨a,b,c,d,e,f,hn,he⟩ := hc
  have hf : f = 0 := by simpa using he _ ho
  subst f
  have hxr : x.re ≠ 0 := fun hh => hx' (Complex.ext hh hi)
  have hyr : y.re ≠ 0 := fun hh => hy' (Complex.ext hh hj)
  have hxy : x.re ≠ y.re := fun hh => hne (Complex.ext hh (hi.trans hj.symm))
  have hu : a*x.re+d = 0 := by
    apply mul_right_cancel₀ hxr
    have hh := he x hx
    rw [hi] at hh
    linarith
  have hv : a*y.re+d = 0 := by
    apply mul_right_cancel₀ hyr
    have hh := he y hy
    rw [hj] at hh
    linarith
  have ha : a = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
    linarith
  subst a
  have hd : d = 0 := by simpa using hu
  subst d
  have hp (w) (hw : w ∈ P) : w.im*(b*w.re+c*w.im+e) = 0 := by
    linarith only [he w hw]
  have hbc : b ≠ 0 ∨ c ≠ 0 := by
    by_contra! hbc
    obtain ⟨rfl,rfl⟩ := hbc
    have hh : e = 0 := by simpa using (mul_eq_zero.mp (hp z hz)).resolve_left hk
    simp [hh] at hn
  apply h.two_lines_card (a:=0) (b:=1) (c:=0) (f:=e) (Or.inr one_ne_zero) hbc
  intro w hw
  simpa using mul_eq_zero.mp (hp w hw)

theorem general_of_conic (h : LineBound P B) (hc : OnConic P) (hn : 2*B < P.card) :
    General P := by
  intro a ha b hb c hc' hab hac hbc he
  obtain ⟨d,hd,hnd⟩ := h.exists_third (by omega) hab
  have had : a ≠ d := ne₁₃_of_not_collinear hnd
  have ht : turn a b d ≠ 0 := fun h' => hnd ((collinear_iff_turn hab had).mpr h')
  let F := frame a b d ht
  have ho : F a = 0 := frame_origin ht
  have hi : (F b).im = 0 := frame_b_im ht
  have hj : (F c).im = 0 := by
    rw [show F = frame a b d ht from rfl,frame_im]
    exact (collinear_iff_turn hab hac).mp he
  have hk : (F d).im ≠ 0 := by
    rw [show F = frame a b d ht from rfl,frame_im]
    exact ht
  have hm := (h.image_affine F).horizontal (hc.image_affine F)
    (ho ▸ mem_image_of_mem F ha) (mem_image_of_mem F hb) (mem_image_of_mem F hc')
    (mem_image_of_mem F hd) hi hj hk
    (by rw [← ho];exact F.injective.ne hab.symm)
    (by rw [← ho];exact F.injective.ne hac.symm) (F.injective.ne hbc)
  rw [card_image_of_injective _ F.injective] at hm
  exact hn.not_ge hm

end LineBound

end Directions.BandGap.Lift

