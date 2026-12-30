module

public import Addenda.Asymptotics.BadBound

/-!
# Unique tangent position on a non-polygon axis
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Tangencies

open Atoms Frequency
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}

open Chord

def point (u x : ℂ) := (x*conj u).re⁻¹ • u

theorem not_perp (hh : 0 < h) (hv : Even h) (hu : u ≠ 0) (hp : code u ∉ roots h)
    (hx : x ∈ roots h) : (x*conj u).re ≠ 0 := by
  intro he
  have ht := Complex.add_conj (x*conj u)
  rw [he,mul_zero,ofReal_zero,map_mul,starRingEnd_self_apply] at ht
  have hc : code u = -(x*x) := by
    rw [code,div_eq_iff (by simpa using hu)]
    linear_combination x*ht - u*unit_conj (roots_unit hh hx)
  exact hp (hc.symm ▸ Moving.neg_root hh hv (mul_mem_roots hh hx hx))

theorem point_proj (u x y : ℂ) :
    (y*conj (point u x)).re = (x*conj u).re⁻¹*(y*conj u).re := by
  rw [point,real_smul,map_mul,conj_ofReal,mul_left_comm y,re_ofReal_mul]

theorem tangent (hh : 0 < h) (hv : Even h) (hu : u ≠ 0) (hp : code u ∉ roots h)
    (hx : x ∈ roots h) :
    code (point u x) = code u ∧ Touch (point u x) x ∧ 1 < ‖point u x‖ := by
  have hn := not_perp hh hv hu hp hx
  have hc : code (point u x) = code u := code_smul u (inv_ne_zero hn)
  have hu' := roots_unit hh hx
  have ht : Touch (point u x) x := by
    rw [contact hu',point_proj,inv_mul_cancel₀ hn]
  refine ⟨hc,ht,ht.outside hu' ?_⟩
  intro hq
  have he : x = point u x := by
    by_contra hn'
    exact (Moving.dot_lt hu' hq hn').ne ((contact hu').mp ht)
  exact Spectrum.no_vertex hh hp x hx ((code_unit hu').symm.trans (by rw [he,hc]))

theorem summit (hh : 0 < h) (hv : Even h) (hu : u ≠ 0) (hp : code u ∉ roots h) :
    ∃ t ∈ roots h, ∀ x ∈ roots h, (x*conj (point u t)).re ≤ 1 := by
  obtain ⟨t,ht,hm⟩ := (roots h).exists_max_image (fun y => (y*conj u).re) ⟨_,one_mem_roots hh⟩
  have hn := not_perp hh hv hu hp ht
  have hb := hm _ (Moving.neg_root hh hv ht)
  rw [neg_mul,neg_re] at hb
  have h₁ : 0 < (t*conj u).re := lt_of_le_of_ne (by linarith) hn.symm
  exact ⟨t,ht,fun x hx => by rw [point_proj,inv_mul_le_iff₀ h₁,mul_one];exact hm _ hx⟩

end Tangencies

end Trace

end Directions
