module

public import Directions.NearMinimum.DilationSidon

/-!
# Classifying arbitrary ordered triangles by their three side directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Observers

open Corners Grid Views Views.Spread Dilations
open scoped Classical

abbrev Key := Spread.Direction × Spread.Direction × Spread.Direction

variable {P S O X Y : Finset ℂ} {a b d : Tri} {p q x y u v z w : ℂ}
    {I J : Finset ℕ} {V U : ℕ → Finset ℂ} {T : ℕ → Tri}
    {i j n m N r c K L H h g B M : ℕ} {k : Key} {F : PlaneMap}

def sides (d : Tri) : Key := (ray (d.b-d.a),ray (d.c-d.b),ray (d.a-d.c))

theorem same_point (hp : General P) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hne : y ≠ x) (hne' : z ≠ x) (he : ray (x-y) = ray (x-z)) : y=z := by
  by_contra h
  apply hp _ hx _ hy _ hz hne.symm hne'.symm h
  rw [collinear_iff_code hne.symm hne'.symm,code_sub_swap,code_sub_swap z]
  exact (ray_eq_iff (sub_ne_zero.mpr hne.symm) (sub_ne_zero.mpr hne'.symm)).mp he

theorem rays_inj (hp : General P) (ha : a.Proper P) (hx : x ∈ P) (hy : y ∈ P)
    (hx' : x ∉ a.pts) (hy' : y ∉ a.pts) (he : a.rays x = a.rays y) : x=y :=
  same_point hp ha.1 hx hy (Tri.outside hx').1 (Tri.outside hy').1 (congrArg Prod.fst he)

theorem det_iff_ray (hx : x ≠ y) (hz : z ≠ w) :
    det (x-y) (z-w) = 0 ↔ ray (x-y) = ray (z-w) :=
  (code_eq_iff_det (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hz)).symm.trans
    (ray_eq_iff (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hz)).symm

theorem ray_swap (x y : ℂ) (hne : x ≠ y) : ray (x-y) = ray (y-x) :=
  (ray_eq_iff (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hne.symm)).mpr (code_sub_swap ..)

theorem side_root (hp : General P) (ha : a.Proper P) (hb : b.Proper P)
    (he : sides a = sides b) (hr : a.a=b.a) : a=b := by
  simp only [sides,Prod.mk.injEq] at he
  obtain ⟨h₁,_,h₂⟩ := he
  rw [ray_swap a.b a.a ha.2.2.2.1.symm,ray_swap b.b b.a hb.2.2.2.1.symm,←hr] at h₁
  rw [←hr] at h₂
  have hx := same_point hp ha.1 ha.2.1 hb.2.1 ha.2.2.2.1.symm
    (hr.symm ▸ hb.2.2.2.1.symm) h₁
  have hy := same_point hp ha.1 ha.2.2.1 hb.2.2.1 ha.2.2.2.2.1.symm
    (hr.symm ▸ hb.2.2.2.2.1.symm) h₂
  cases a
  cases b
  simp_all only

theorem matched (hx : x ∉ a.pts) (hy : y ∉ b.pts) (he : a.rays x = b.rays y) :
    Matches a.a a.b a.c b.a b.b b.c x y := by
  obtain ⟨hx,h₁,h₂⟩ := Tri.outside hx
  obtain ⟨hy,h₃,h₄⟩ := Tri.outside hy
  simp only [Matches,det_iff_ray hx hy,det_iff_ray h₁ h₃,det_iff_ray h₂ h₄,
    ray_swap _ _ hx,ray_swap _ _ hy,ray_swap _ _ h₁,ray_swap _ _ h₂,
    ray_swap _ _ h₃,ray_swap _ _ h₄]
  exact (by simpa only [Tri.rays,Prod.mk.injEq] using he)

end Observers

end Directions
