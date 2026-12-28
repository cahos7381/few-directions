module

public import Directions.NearMinimum.ObservationWindow

/-!
# Recovering direction records from a chart
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Observers

open Corners Grid Views Views.Spread Dilations
open scoped Classical

variable {P S O X Y : Finset ℂ} {a b d : Tri} {p q x y u v z w : ℂ}
    {I J : Finset ℕ} {V U : ℕ → Finset ℂ} {T : ℕ → Tri}
    {i j n m N r c K L H h g B M : ℕ} {k : Key} {F : PlaneMap}
    {e f : ℕ × ℂ}
    {D : Finset ℝ} {Z : Finset Direction} {A b₀ H₀ : ℕ}

theorem ray_chart (hf : Set.InjOn re ↑(P.image F)) (hx : x ∈ P) (hp : p ∈ P)
    (hy : y ∈ P) (hq : q ∈ P) (h : x ≠ p) (h' : y ≠ q) :
    ray (x-p) = ray (y-q) ↔ slope (F p) (F x) = slope (F q) (F y) := by
  have hs (z w : ℂ) (hz : z ∈ P) (hw : w ∈ P) (hne : z ≠ w) :
      wrap (slope (F w) (F z)) = code (F z-F w) := by
    have hn : (F z-F w).re ≠ 0 :=
      sub_ne_zero.mpr (fun he => hne (F.injective
        (hf (mem_image_of_mem _ hz) (mem_image_of_mem _ hw) he)))
    exact (congrArg wrap (chart_slope hn)).trans (wrap_slope hn)
  constructor
  · intro he
    rw [←asSlope_ray F h,←asSlope_ray F h',he]
  intro he
  rw [ray_eq_iff (sub_ne_zero.mpr h) (sub_ne_zero.mpr h'),←code_affine_iff F h h',
    ←hs _ _ hx hp h,←hs _ _ hy hq h',he]

namespace Sample
variable (cfg : Sample P I T V)
include cfg

theorem chart (hf : Set.InjOn re ↑(P.image F)) :
    (observations I T V).card =
      ((entries I V).image (fun e => ((T e.1).move F).slopes (F e.2))).card := by
  rw [←entries_image]
  apply card_image_eq_of_fibers
  rintro ⟨i,p⟩ he ⟨j,q⟩ hf'
  obtain ⟨hi,hp⟩ := entry.mp he
  obtain ⟨hj,hq⟩ := entry.mp hf'
  obtain ⟨hx,hy,hz,_⟩ := cfg.triangles i hi
  obtain ⟨hu,hv,hw,_⟩ := cfg.triangles j hj
  obtain ⟨h₁,h₂,h₃⟩ := Tri.outside (cfg.legal i hi p hp)
  obtain ⟨h₄,h₅,h₆⟩ := Tri.outside (cfg.legal j hj q hq)
  have hP := cfg.sub i hi hp
  have hQ := cfg.sub j hj hq
  simp only [record,Tri.rays,Tri.move,Tri.slopes,Prod.mk.injEq,
    ray_chart hf hx hP hu hQ h₁.symm h₄.symm,ray_chart hf hy hP hv hQ h₂.symm h₅.symm,
    ray_chart hf hz hP hw hQ h₃.symm h₆.symm]

theorem move (F : PlaneMap) :
    Sample (P.image F) I (fun i => (T i).move F) (moved F V) := by
  refine ⟨cfg.gen.image_affine _,fun i hi => Tri.move_proper F (cfg.triangles i hi),?_,
    fun i hi => image_subset_image (cfg.sub i hi),?_⟩
  · intro i hi j hj he
    apply cfg.unique hi hj
    change (T i).move F = (T j).move F at he
    revert he
    cases T i
    cases T j
    simp [Tri.move,F.injective.eq_iff]
  intro i hi p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  simpa [Tri.move_pts,mem_image,F.injective.eq_iff] using cfg.legal i hi _ hx

end Sample

end Observers

end Directions
