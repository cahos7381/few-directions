/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderParallel
public import Odd31.Segments.SystemOrderBasic
public import Odd31.Index.FamilyOverlap

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Orientation-preserving or orientation-reversing bijections convey the
unique balanced centre. This lets us reason in centred coordinates in
both the infinite and the finite part of the classification. -/

namespace System

open Atlas

variable {P Q : Finset ℂ} {g : ℂ → ℂ} {o x y z r : ℂ}

theorem Oriented.maps (h : Oriented P Q g) (hx : x ∈ P) : g x ∈ Q := by
  rw [←h.2.1]
  exact mem_image_of_mem g hx

theorem Oriented.onto (h : Oriented P Q g) (hy : y ∈ Q) : ∃ x ∈ P, g x = y := by
  rw [←h.2.1] at hy
  exact mem_image.mp hy

theorem Oriented.card (h : Oriented P Q g) : P.card = Q.card := by
  rw [←h.2.1,card_image_of_injOn h.1]

theorem Oriented.filtered (h : Oriented P Q g) (p q : ℂ → Prop)
    [DecidablePred p] [DecidablePred q] (he : ∀ z ∈ P, p z ↔ q (g z)) :
    (P.filter p).card = (Q.filter q).card := by
  rw [←h.2.1,filter_image,card_image_of_injOn (h.1.mono (by
    intro z hz;exact (mem_filter.mp hz).1))]
  exact congrArg Finset.card (filter_congr he)

theorem signed_ray (hx : x ≠ o) (hr : turn o x r ≠ 0) (s : ℤ) :
    (∃ t : ℝ, signReal t = s ∧ y-o = t • (x-o)) ↔
      turn o x y = 0 ∧ signReal (turn o r x * turn o r y) = s := by
  have hnr : turn o r x ≠ 0 := by
    rw [turn,det_swap]
    exact neg_ne_zero.mpr hr
  have hs (t : ℝ) (ht : y-o = t • (x-o)) :
      signReal (turn o r x * turn o r y) = signReal t := by
    have he : turn o r x * turn o r y = t * (turn o r x)^2 := by
      simp only [turn,ht,det_smul_right]
      ring
    rw [he,sign_mul,signReal_pos.mpr (sq_pos_of_ne_zero hnr),mul_one]
  constructor
  · rintro ⟨t,h₁,h₂⟩
    exact ⟨by rw [turn,h₂,det_smul_right,det_self,mul_zero],(hs t h₂).trans h₁⟩
  rintro ⟨he,hf⟩
  have hm : ∃ t : ℝ, y-o = t • (x-o) := by
    by_cases hy : y=o
    · exact ⟨0,by rw [hy,sub_self,zero_smul]⟩
    obtain ⟨t,ht⟩ := (code_eq_iff (sub_ne_zero.mpr hy) (sub_ne_zero.mpr hx)).mp
      ((code_eq_iff_det (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)).mpr he).symm
    exact ⟨_,ht.symm⟩
  obtain ⟨t,ht⟩ := hm
  exact ⟨t,(hs t ht).symm.trans hf,ht⟩

theorem Oriented.signed (h : Oriented P Q g) (hp : Critical P) (ho : o ∈ P)
    (hx : x ∈ P) (hn : x ≠ o) (hy : y ∈ P) (s : ℤ) :
    (∃ t : ℝ, signReal t = s ∧ y-o = t • (x-o)) ↔
      (∃ t : ℝ, signReal t = s ∧ g y-g o = t • (g x-g o)) := by
  obtain ⟨r,hr,he⟩ := off hp hn.symm
  rw [signed_ray hn he,signed_ray ((h.1.ne_iff hx ho).mpr hn) ((h.zero ho hx hr).not.mp he),
    h.zero ho hx hy,h.product ho hr hx hy]

theorem Oriented.balanced (h : Oriented P Q g) (hp : Critical P) (ho : Balanced P o) :
    Balanced Q (g o) := by
  apply balanced_iff_median.mpr
  refine ⟨h.maps ho.mem,?_⟩
  intro y hy hn
  obtain ⟨x,hx,rfl⟩ := h.onto hy
  have hx' := (h.1.ne_iff hx ho.mem).mp hn
  have hf : (Median.forward P o x).card = (Median.forward Q (g o) (g x)).card := by
    apply h.filtered
    intro z hz
    simpa only [signReal_pos] using h.signed hp ho.mem hx hx' hz 1
  have hb : (Median.backward P o x).card = (Median.backward Q (g o) (g x)).card := by
    apply h.filtered
    intro z hz
    simpa only [signReal_neg] using h.signed hp ho.mem hx hx' hz (-1)
  rw [←hf,←hb,ho.median.2 x hx hx']

theorem Oriented.center (h : Oriented P Q g) (hp : Critical P) (ho : Balanced P 0)
    (hv : Balanced Q 0) : g 0 = 0 :=
  (h.balanced hp ho).unique hv

theorem Oriented.gerase (h : Oriented P Q g) (ho : o ∈ P) (hg : General (Q.erase (g o))) :
    General (P.erase o) := by
  intro a ha b hb c hc hab hac hbc huv
  have hm (x : ℂ) (hx : x ∈ P.erase o) : g x ∈ Q.erase (g o) :=
    mem_erase.mpr ⟨(h.1.ne_iff (mem_of_mem_erase hx) ho).mpr (mem_erase.mp hx).1,
      h.maps (mem_of_mem_erase hx)⟩
  have ha' := mem_of_mem_erase ha
  have hb' := mem_of_mem_erase hb
  have hc' := mem_of_mem_erase hc
  apply hg.turn_ne (hm _ ha) (hm _ hb) (hm _ hc) ((h.1.ne_iff ha' hb').mpr hab)
    ((h.1.ne_iff ha' hc').mpr hac) ((h.1.ne_iff hb' hc').mpr hbc)
  exact (h.zero ha' hb' hc').mp ((collinear_iff_turn hab hac).mp huv)

end System

end Directions.Critical
