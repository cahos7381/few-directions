module

public import Addenda.Incidence.TrineAtoms

/-!
# The direction code recovers its free triple and all contacts work
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine

open Atoms Frequency Tangencies Generic
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' : ℂ}

open Triple

theorem rotation (hz : z ≠ 0) (hc : X.card = 3) : key (rotate z X) = z*key X := by
  have hi : Set.InjOn (z*·) ↑X := fun _ _ _ _ e => mul_left_cancel₀ hz e
  rw [key,key,productOf,productOf,rotate,prod_image hi,sum_image hi,sum_image hi]
  rw [prod_mul_distrib,prod_const,hc,←mul_sum]
  simp only [mul_inv,←mul_sum]
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  field_simp

namespace TripleSet
variable (Q : TripleSet h Y)
include Q

theorem unique (T : TripleSet h X) (hk : key X=key Y) : X=Y := by
  have b := T.tile
  rw [hk] at b
  obtain ⟨L,ha⟩ := Q.start b
  obtain ⟨D,s,hM⟩ := Study.matching ha T.clean.size
  obtain ⟨q,hq,hm⟩ := Study.proportional ha T.clean.size hM
  have he : X = rotate q Y := by
    ext x
    constructor
    · intro hx
      exact mem_image.mpr ⟨s x,hM.bij.mapsTo hx,(hm x hx).symm⟩
    intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := hM.bij.surjOn hy
    rwa [←hm z hz]
  rw [he,rotation hq Q.clean.size] at hk
  have hh := mul_right_cancel₀ (unit_ne Q.unit) (hk.trans (one_mul _).symm)
  simpa [hh,rotate] using he

theorem clear : blocked h (key Y) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hxr,u,hu,ho,hc,ht,y,hy,z,hz,hn,hs⟩ := mem_filter.mp hx
  have h₁ := roots_unit Q.pos hxr
  have hm := Moving.neg_root Q.pos Q.ev hy
  have hn' := Moving.neg_root Q.pos Q.ev hz
  have hp := Q.outside
  rw [←hc] at hp
  have b := Tangencies.make Q.pos Q.ev hp (code_norm hu) hxr hm hn'
    (tangent_diff ho h₁ ht hn hs) (tangent_diff ho h₁ ht hn.symm hs.swap)
    (by rw [←neg_add,neg_ne_zero];exact not_diameter Q.pos hu hp hy hs) (repeated hu ht hs)
  have ht' : ({x,-y,-z} : Finset ℂ) ⊆ roots h := insert_subset hxr
    (insert_subset hm (singleton_subset_iff.mpr hn'))
  have hr : x^2 * -y * -z ∈ roots h := by
    rw [pow_two]
    exact mul_mem_roots Q.pos (mul_mem_roots Q.pos (mul_mem_roots Q.pos hxr hxr) hm) hn'
  rw [hc] at b
  obtain ⟨_,ha⟩ := Q.start (Generic.weighted ht' hr b)
  have hl := Study.three ha
  have hu := b.size
  have hsize : ({x,-y,-z} : Finset ℂ).card=3 := by omega
  obtain ⟨D,s,hM⟩ := Study.matching ha hsize
  have he := b.weight
  rw [sum_congr rfl (fun i hi => Study.ones ha hsize hM (mem_marks.mp hi)),sum_const,
    mark_size,hsize] at he
  norm_num at he

end TripleSet

end Trine

end Trace

end Directions
