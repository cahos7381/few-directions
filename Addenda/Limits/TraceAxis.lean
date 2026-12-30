module

public import Addenda.Limits.TracePencil
public import Directions.Occupancy.PolarBound
public import Directions.Occupancy.Tangents

/-!
# Bounded multiplicities of the chord ratios away from two values
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

def group (A : Finset ℂ) (u v : ℂ) (l : ℝ) :=
  A.offDiag.filter fun s => ratio u v s = l

def special (u v : ℂ) (l : ℝ) := l = 1 ∨ u = l • v

theorem anchor {p : ℂ} (hp : (1-l) • p = u - l • v)
    (ht : turn x y u = l*turn x y v) : (1-l)*turn x y p = 0 := by
  have h₁ := congrArg re hp
  have h₂ := congrArg im hp
  simp only [smul_re,smul_im,smul_eq_mul,sub_re,sub_im,turn,det] at *
  linear_combination ht + (y.re-x.re)*h₂ - (y.im-x.im)*h₁

theorem on_axis {p : ℂ} (hp : (1-l) • p = u - l • v) : turn p u v = 0 := by
  have h₁ := congrArg re hp
  have h₂ := congrArg im hp
  simp only [smul_re,smul_im,smul_eq_mul,sub_re,sub_im,turn,det] at *
  linear_combination (v.re-p.re)*h₂ - (v.im-p.im)*h₁

theorem ratio_identity (x y z u v : ℂ) :
    turn x y u*turn x z v - turn x y v*turn x z u = turn x y z*turn x u v := by
  simp only [turn,det,sub_re,sub_im]
  ring

namespace Pair

variable (p : Pair O A u v)
include p

theorem inj {x y z : ℂ} (hy : (x,y) ∈ A.offDiag) (hz : (x,z) ∈ A.offDiag)
    (he : ratio u v (x,y) = ratio u v (x,z)) : y = z := by
  by_contra hn
  have hf := (div_eq_div_iff (p.good hy).2 (p.good hz).2).mp he
  obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hy
  obtain ⟨_,hz,hxz⟩ := mem_offDiag.mp hz
  have ha := p.gen.turn_ne (p.sub hx) (p.sub hy) (p.sub hz) hxy hxz hn
  have hb := p.gen.turn_ne (p.sub hx) p.left p.right (p.ul hx) (p.vr hx) p.diff
  apply mul_ne_zero ha hb
  rw [←ratio_identity]
  exact sub_eq_zero.mpr (hf.trans (mul_comm ..))

theorem group_inj (l : ℝ) : Set.InjOn Prod.fst (↑(group A u v l) : Set (ℂ × ℂ)) := by
  rintro ⟨x,y⟩ hy ⟨z,w⟩ hw he
  change x = z at he
  subst z
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  obtain ⟨hw,hw'⟩ := mem_filter.mp hw
  exact Prod.ext rfl (p.inj hy hw (hy'.trans hw'.symm))

theorem group_card (l : ℝ) : (group A u v l).card ≤ A.card :=
  card_le_card_of_injOn Prod.fst (fun _ hs => (mem_offDiag.mp (mem_filter.mp hs).1).1)
    (p.group_inj l)

theorem narrow (hh : 0 < h) (ha : A ⊆ roots h) (hn : ¬special u v l) :
    (group A u v l).card ≤ 18 := by
  obtain ⟨hl,hu⟩ := not_or.mp hn
  have hd := sub_ne_zero.mpr (Ne.symm hl)
  let c := (1-l)⁻¹ • (u-l • v)
  have he : (1-l) • c = u-l • v := smul_inv_smul₀ hd _
  have hc : c ≠ 0 := by
    intro hh
    rw [hh,smul_zero] at he
    exact hu (sub_eq_zero.mp he.symm)
  have hne (x) (hx : x ∈ A) : c ≠ x := by
    intro e
    exact p.gen.turn_ne (p.sub hx) p.left p.right (p.ul hx) (p.vr hx) p.diff
      (by rw [←e];exact on_axis he)
  by_cases hg : (group A u v l).Nonempty
  · have hd' (s) (hs : s ∈ group A u v l) : code (s.1-c) = -(s.1*s.2) := by
      obtain ⟨hs,hr⟩ := mem_filter.mp hs
      have ht := (div_eq_iff (p.good hs).2).mp hr
      have hv := (mul_eq_zero.mp (anchor he ht)).resolve_left hd
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hs
      rw [code_sub_swap,←code_chord (p.unit _ hx) (p.unit _ hy) hxy,code_sub_swap s.1 s.2]
      exact ((code_eq_iff_det (sub_ne_zero.mpr hxy.symm) (sub_ne_zero.mpr (hne _ hx))).mpr hv).symm
    have ho : ‖c‖ ≠ 1 := by
      intro ho
      obtain ⟨s,hs⟩ := hg
      have hx := hd' s hs
      obtain ⟨ha,hb,_⟩ := mem_offDiag.mp (mem_filter.mp hs).1
      rw [code_chord (p.unit _ ha) ho (hne _ ha).symm,neg_inj] at hx
      exact hne _ hb (mul_left_cancel₀ (unit_ne (p.unit _ ha)) hx)
    apply le_trans _ (Polar.all_bound hh hc ho)
    apply card_le_card_of_injOn Prod.fst _ (p.group_inj l)
    intro s hs
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_filter.mp hs).1
    refine mem_filter.mpr ⟨ha hx,?_⟩
    have hu := (Chord.partner_eq (p.unit _ hx) c).trans (hd' s hs)
    rw [neg_inj] at hu
    rw [mul_left_cancel₀ (unit_ne (p.unit _ hx)) hu]
    exact ha hy
  rw [not_nonempty_iff_eq_empty.mp hg,card_empty]
  omega

end Pair

end Trace

end Directions
