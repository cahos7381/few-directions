module

public import Directions.NearMinimum.OddReduction
public import Directions.Occupancy.RootIncidence

/-!
# Orienting the secants of a regular polygon from an external point

On any secant, the two ends have strictly opposite signs relative
to the polar line. Thus a secant can be indexed unambiguously by
the end in the open arc cut off by the two tangents.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Chord Twin

variable {x y p : ℂ} {h r : ℕ}

theorem Chord.Through.polar_product (hc : Through p x y) :
    (y*conj p-1)*(x*conj p-1) = ((1-‖p‖^2 : ℝ) : ℂ) := by
  rw [ofReal_sub,ofReal_one,ofReal_pow,←Complex.mul_conj']
  unfold Through at hc
  linear_combination conj p * hc

theorem Chord.Through.side (hc : Through p x y) (hp : 1 < ‖p‖) (hx : ‖x‖ = 1) :
    1 < (x*conj p).re ↔ (y*conj p).re < 1 := by
  have hn : x*conj p - 1 ≠ 0 := by
    intro e
    have hv := congrArg norm (sub_eq_zero.mp e)
    rw [norm_mul,hx,norm_conj,one_mul,norm_one] at hv
    exact hp.ne' hv
  have hm := congrArg Complex.re ((eq_div_iff hn).mpr hc.polar_product)
  rw [div_re,ofReal_im,zero_mul,zero_div,add_zero,ofReal_re,sub_re,sub_re,one_re] at hm
  have hs : 1-‖p‖^2 < 0 := by nlinarith
  conv => rhs; rw [←sub_neg,hm,div_neg_iff]
  have hh := normSq_pos.mpr hn
  simp only [not_lt.mpr hh.le,hh,and_false,and_true,false_or]
  exact ⟨fun h => mul_neg_of_neg_of_pos hs (by linarith),
    fun h => by
      by_contra! hv
      exact h.not_ge (mul_nonneg_of_nonpos_of_nonpos hs.le (sub_nonpos.mpr hv))⟩




theorem Chord.Through.oriented (hc : Through p x y) (hp : 1 < ‖p‖)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hn : x ≠ y) :
    1 < (x*conj p).re ∨ 1 < (y*conj p).re := by
  rcases lt_trichotomy (x*conj p).re 1 with h|h|h
  · exact Or.inr ((hc.swap.side hp hy).mpr h)
  · exact (hn (through_unique hp.ne' hx ((contact hx).mpr h) hc)).elim
  exact Or.inl h

namespace Solo

def heads (h : ℕ) (p : ℂ) := (arc h p).filter (fun x => partner p x ∈ roots h)

theorem mem_heads : x ∈ heads h p ↔
    x ∈ roots h ∧ 1 < (x*conj p).re ∧ partner p x ∈ roots h := by
  rw [heads,mem_filter,mem_arc,and_assoc]

structure External (h : ℕ) (p : ℂ) : Prop where
  pos : 0 < h
  outside : 1 < ‖p‖

namespace External

theorem off (e : External h p) : ‖p‖ ≠ 1 := e.outside.ne'

theorem nz (e : External h p) : p ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans e.outside)

theorem side (e : External h p) (hx : x ∈ heads h p) :
    (partner p x*conj p).re < 1 := by
  obtain ⟨h₁,h₂,_⟩ := mem_heads.mp hx
  have hu := roots_unit e.pos h₁
  exact ((through_partner hu e.off).side e.outside hu).mp h₂

theorem different (e : External h p) (hx : x ∈ heads h p) : x ≠ partner p x := by
  have hl := (mem_heads.mp hx).2.1
  have hu := e.side hx
  intro he
  rw [←he] at hu
  exact hl.not_ge hu.le

theorem orient (e : External h p) (hx : x ∈ roots h) (hy : y ∈ roots h)
    (hn : x ≠ y) (hc : Through p x y) : x ∈ heads h p ∨ y ∈ heads h p := by
  have hx' := roots_unit e.pos hx
  have hy' := roots_unit e.pos hy
  rcases hc.oriented e.outside hx' hy' hn with h|h
  · exact Or.inl (mem_heads.mpr ⟨hx,h,by rwa [hc.partner_eq hx' e.off]⟩)
  exact Or.inr (mem_heads.mpr ⟨hy,h,by rwa [hc.swap.partner_eq hy' e.off]⟩)

theorem partner_back (e : External h p) (hx : x ∈ heads h p) :
    partner p (partner p x) = x :=
  (through_partner (roots_unit e.pos (mem_heads.mp hx).1) e.off).swap.partner_eq
    (roots_unit e.pos (mem_heads.mp hx).2.2) e.off

theorem inj (e : External h p) : Set.InjOn (partner p) ↑(heads h p) := by
  intro x hx y hy h
  rw [←e.partner_back hx,h,e.partner_back hy]

end External
end Solo

end Directions
