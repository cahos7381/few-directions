module

public import Lift30.Background.Groups.WeightTangent

/-!
# One outside pair is needed for each mirror pair of chords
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
variable {c d p q b' a' : G}

theorem Perfect.requires_partner (f : Perfect A k N) (hx : x∈endpoints A c)
    (he : x*x∉restricted (single A c)) : ∃ y∈single A c, c/x*y=x*x := by
  have hh (y z : G) (hy : y∈paired A c) (hz : z∈A) (hn : y≠z) (ht : y*z=x*x) :
      ∃ w∈single A c, c/x*w=x*x := by
    have hv := f.small.partner hx hy hz hn ht
    have hu : z∉paired A c := by
      intro hg
      have := f.small.partner hx hg (paired_mem.mp hy).1 hn.symm ((mul_comm ..).trans ht)
      exact hn (hv.trans this.symm)
    exact ⟨z,mem_sdiff.mpr ⟨hz,hu⟩,hv ▸ ht⟩
  obtain ⟨y,hy,z,hz,hn,ht⟩ := mem_restricted.mp (f.tangent _ (paired_mem.mp (mate_mem.mp hx).1).1)
  by_cases h : y∈paired A c
  · exact hh y z h hz hn ht
  by_cases h' : z∈paired A c
  · exact hh z y h' hy hn.symm ((mul_comm ..).trans ht)
  exact (he (mem_restricted.mpr ⟨y,mem_sdiff.mpr ⟨hy,h⟩,z,mem_sdiff.mpr ⟨hz,h'⟩,hn,ht⟩)).elim

theorem Perfect.alternative (f : Perfect A k N) (hx : x∈endpoints A c) :
    x*x∈restricted (single A c) ∨ (c/x)*(c/x)∈restricted (single A c) := by
  by_contra! h
  obtain ⟨y,hy,he⟩ := f.requires_partner hx h.1
  obtain ⟨z,hz,ht⟩ := f.requires_partner (reflect_mem hx) h.2
  rw [div_div_cancel] at ht
  have hv : c*(y*z)=c*c := by
    calc
      _ = (c/x*y)*(x*z) := by rw [mul_mul_mul_comm (c/x),div_mul_cancel]
      _ = _ := by rw [he,ht,mul_mul_mul_comm x x,mul_div_cancel]
  have hw := mul_left_cancel hv
  have : c/y=z := div_eq_iff_eq_mul.mpr (hw.symm.trans (mul_comm ..))
  exact (mem_sdiff.mp hy).2 (paired_mem.mpr ⟨(mem_sdiff.mp hy).1,by rw [this];exact (mem_sdiff.mp hz).1⟩)

end Pressure

end Directions
