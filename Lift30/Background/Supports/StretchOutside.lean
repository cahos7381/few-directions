module

public import Lift30.Background.Supports.StretchTriple

/-!
# Splitting endpoints by their tangent witnesses
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Energy Incidence
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q u' v' : G}
def paid (A : Finset G) (c : G) := (endpoints A c).filter fun x =>
  x∈bare A ∨ x*x∈restricted (single A c)

variable (f : Focus A k c)
include f

theorem Focus.unpaid (hx : x∈endpoints A c) (hh : x∉paid A c)
    (hr : x/(c/x)∉heavy A) : ∃ y∈single A c, c/x*y=x*x := by
  have ht : x*x∈restricted A := by
    by_contra hs
    exact hh (mem_filter.mpr ⟨hx,.inl (mem_filter.mpr ⟨(mem_filter.mp hx).1,hs⟩)⟩)
  have hv (a b : G) (ha : a∈paired A c) (hb : b∈A) (hn : a≠b) (he : a*b=x*x) :
      ∃ y∈single A c, c/x*y=x*x := by
    rcases f.partner hx ha hb hn he with rfl|rfl
    · exact ⟨b,mem_sdiff.mpr ⟨hb,fun h => hr (f.triple hx h he hn)⟩,he⟩
    exact (hr (f.triple hx ha ((mul_comm ..).trans he) hn.symm)).elim
  obtain ⟨a,ha,b,hb,hn,he⟩ := mem_restricted.mp ht
  by_cases h₁ : a∈paired A c
  · exact hv a b h₁ hb hn he
  by_cases h₂ : b∈paired A c
  · exact hv b a h₂ ha hn.symm ((mul_comm ..).trans he)
  exact (hh (mem_filter.mpr ⟨hx,.inr (mem_restricted.mpr ⟨a,mem_sdiff.mpr ⟨ha,h₁⟩,b,
    mem_sdiff.mpr ⟨hb,h₂⟩,hn,he⟩)⟩)).elim

theorem Focus.alternative (hx : x∈endpoints A c) :
    x∈paid A c ∨ c/x∈paid A c ∨ x/(c/x)∈heavy A := by
  by_contra! h
  have hr : c/x/(c/(c/x))∉heavy A := by
    intro he
    apply h.2.2
    obtain ⟨-,hh,hs⟩ := mem_filter.mp he
    rw [div_div_cancel,←inv_div] at hh hs
    obtain ⟨ha,hb⟩ := paired_mem.mp (mate_mem.mp hx).1
    exact mem_filter.mpr ⟨div_mem_div ha hb,fun hf => hh (by
      rw [←mul_inv, hf,inv_one]),by rwa [r_inv] at hs⟩
  obtain ⟨y,hy,he⟩ := f.unpaid hx h.1 h.2.2
  obtain ⟨z,hz,ht⟩ := f.unpaid (reflect_mem hx) h.2.1 hr
  rw [div_div_cancel] at ht
  have hv : c*(y*z)=c*c := by
    calc
      _ = (c/x*y)*(x*z) := by rw [mul_mul_mul_comm (c/x),div_mul_cancel]
      _ = _ := by rw [he,ht,mul_mul_mul_comm x x,mul_div_cancel]
  have hw := mul_left_cancel hv
  have : c/y=z := div_eq_iff_eq_mul.mpr (hw.symm.trans (mul_comm ..))
  exact (mem_sdiff.mp hy).2 (paired_mem.mpr ⟨(mem_sdiff.mp hy).1,
    by rw [this];exact (mem_sdiff.mp hz).1⟩)

end Pressure

end Directions
