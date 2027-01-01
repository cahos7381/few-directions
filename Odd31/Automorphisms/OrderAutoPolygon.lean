/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Automorphisms.OrderAutoMirror

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Symmetry

open Atlas Directions.Critical.System OrderTypes

open Complex
open scoped ComplexConjugate

variable {P : Finset ℂ} {x : ℂ} {s : ℕ}

theorem rotation (hn : x ≠ 0) (h : ∀ z ∈ P, x*z ∈ P) :
    ∃ F : PlaneMap, Signed P P F 1 ∧ F 1=x := by
  have hd : 0 < x.re*x.re-(-x.im)*x.im := by
    have hp := Complex.normSq_pos.mpr hn
    rw [Complex.normSq_apply] at hp
    linarith
  let F := changeAxes x.re (-x.im) x.im x.re 0 0 hd.ne'
  have he (z : ℂ) : F z=x*z := by apply Complex.ext <;> simp [F] <;> ring
  refine ⟨F,?_,by rw [he,mul_one]⟩
  apply matrix (by rw [he,mul_zero])
  · rw [he,he,mul_one,signReal_pos]
    simp [det]
    linarith
  exact fun z hz => (he z).symm ▸ h z hz

def reflect := changeAxes 1 0 0 (-1) 0 0 (by norm_num)

theorem reflection (h : ∀ z ∈ P, conj z ∈ P) : Signed P P reflect (-1) := by
  have he (z : ℂ) : reflect z=conj z := by apply Complex.ext <;> simp [reflect]
  apply matrix (by simp [he])
  · norm_num [he,det,signReal]
  exact fun z hz => (he z).symm ▸ h z hz

theorem central (A : Finset ℂ) : ∃ F : PlaneMap, Signed (doubled A) (doubled A) F 1 ∧
    ∀ z : ℂ, F z = -z := by
  let F := changeAxes (-1) 0 0 (-1) 0 0 (by norm_num)
  have he (z : ℂ) : F z = -z := by apply Complex.ext <;> simp [F]
  refine ⟨F,?_,he⟩
  apply matrix (by simp [he])
  · norm_num [he,det,signReal]
  exact fun z hz => (he z).symm ▸ neg_doubled hz

theorem polygon (hs : 2 ≤ s) : Profile (insert 0 (roots (2*s))) (2*s) (2*s) := by
  let P := insert 0 (roots (2*s))
  have hl : 0<2*s := by omega
  have hz : (1:ℂ) ∈ P := mem_insert_of_mem ((mem_roots hl).mpr (one_pow _))
  have hc : Critical P := (FamilyKey.polygon s hs).model_critical
  have hb : Balanced P 0 := (FamilyKey.polygon s hs).balanced
  have ht : Answer P 1 1 (roots (2*s)) := by
    constructor
    · intro f hf
      have he := hf.oriented.center hc hb hb
      have hn : f 1 ≠ 0 := he ▸ ((hf.injects.ne_iff hz hb.mem).mpr one_ne_zero)
      exact (mem_insert.mp (hf.maps hz)).resolve_left hn
    intro x hx
    have hn : x ≠ 0 := by
      intro he
      rw [mem_roots hl,he,zero_pow hl.ne'] at hx
      exact zero_ne_one hx
    apply rotation hn
    intro z hm
    rcases mem_insert.mp hm with rfl|hm'
    · rw [mul_zero];exact mem_insert_self ..
    exact mem_insert_of_mem (mul_mem_roots hl hx hm')
  have hr : Signed P P reflect (-1) := by
    apply reflection
    intro z hm
    rcases mem_insert.mp hm with rfl|hm'
    · rw [map_zero];exact mem_insert_self ..
    apply mem_insert_of_mem
    rw [mem_roots hl,←map_pow,(mem_roots hl).mp hm',map_one]
  have hw := ht.profile hr hc hb hz one_ne_zero
  rwa [card_roots hl] at hw

end Symmetry

end Directions.Critical
