/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Real.CGRealBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.RealModel

/-! A real-linear projection preserving a prescribed finite set of
labels. Slopes commute with it whenever all heights are real. -/

variable {A S : Finset ℂ} {P T : Finset Point} {p z : Point} {c : ℝ}

def shadow (c : ℝ) (x : ℂ) : ℝ := x.re+c*x.im

def flatten (c : ℝ) (x : ℂ) : ℂ := shadow c x

def point (c : ℝ) (p : Point) : Point := (flatten c p.1,p.2)

theorem fixed (c : ℝ) {x : ℂ} (h : x.im=0) : flatten c x=x := by
  apply Complex.ext
  · simp [flatten,shadow,h]
  simp [flatten,h]

theorem generic_param (S : Finset ℂ) : ∃ c : ℝ, Set.InjOn (shadow c) ↑S := by
  let bad := (S ×ˢ S).image fun r => (r.2.re-r.1.re)/(r.1.im-r.2.im)
  obtain ⟨c,hc⟩ := _root_.Infinite.exists_notMem_finset bad
  refine ⟨c,?_⟩
  intro x hx y hy h
  unfold shadow at h
  by_cases hi : x.im=y.im
  · rw [hi] at h
    exact Complex.ext (add_right_cancel h) hi
  apply False.elim
  apply hc
  refine mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,?_⟩
  change (y.re-x.re)/(x.im-y.im)=c
  rw [div_eq_iff (sub_ne_zero.mpr hi)]
  linarith

theorem flatten_inj (h : Set.InjOn (shadow c) ↑S) : Set.InjOn (flatten c) ↑S :=
  fun _ hx _ hy he => h hx hy (Complex.ofReal_injective he)

theorem point_inj (h : Set.InjOn (shadow c) ↑(P.image Prod.fst)) :
    Set.InjOn (point c) ↑P := by
  intro x hx y hy he
  exact Prod.ext (flatten_inj h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    (Prod.mk.inj he).1) (Prod.mk.inj he).2

theorem label_inj {D : Finset (Option ℂ)}
    (h : Set.InjOn (shadow c) ↑(D.image (fun d => d.getD 0))) :
    Set.InjOn (Option.map (flatten c)) ↑D := by
  rintro (_|x) hx (_|y) hy he
  · rfl
  · cases he
  · cases he
  exact congrArg some (flatten_inj h
    (mem_image_of_mem (fun d : Option ℂ => d.getD 0) hx)
    (mem_image_of_mem (fun d : Option ℂ => d.getD 0) hy) (Option.some.inj he))

theorem divided (c : ℝ) (x y : ℂ) (hy : y.im=0) :
    flatten c (x/y)=flatten c x/y := by
  have he : (y.re:ℂ)=y := Complex.ext rfl hy.symm
  rw [←he,flatten,flatten,shadow,shadow,Complex.div_ofReal_re,Complex.div_ofReal_im,
    ←mul_div_assoc,←add_div,Complex.ofReal_div]

theorem difference (c : ℝ) (x y : ℂ) : flatten c (x-y)=flatten c x-flatten c y := by
  unfold flatten shadow
  rw [←Complex.ofReal_sub,Complex.sub_re,Complex.sub_im]
  congr 1
  ring

theorem slope_map (c : ℝ) (hp : p.2.im=0) (hz : z.2.im=0) :
    slope (point c p) (point c z) = Option.map (flatten c) (slope p z) := by
  unfold slope point
  dsimp only
  split
  · rfl
  rw [Option.map_some,divided c _ _ (by simp [hp,hz]),difference]

theorem directions_map (h : Set.InjOn (point c) ↑P) (hr : ∀ p∈P, p.2.im=0) :
    directions (P.image (point c))=(directions P).image (Option.map (flatten c)) := by
  ext d
  constructor
  · intro hd
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp hd
    obtain ⟨hu,hv,hn⟩ := mem_offDiag.mp hu
    change u∈P.image (point c) at hu
    change v∈P.image (point c) at hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have he : x≠y := fun he => hn (congrArg (point c) he)
    exact mem_image.mpr ⟨slope x y,mem_image.mpr
      ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,he⟩,rfl⟩,(slope_map c (hr x hx) (hr y hy)).symm⟩
  intro hd
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hx
  exact mem_image.mpr ⟨(point c x,point c y),mem_offDiag.mpr
    ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,fun he => hn (h hx hy he)⟩,
    slope_map c (hr x hx) (hr y hy)⟩

end Directions.Critical.ComplexGap.RealModel
