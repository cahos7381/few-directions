module

public import Lift30.Background.Rigidity.IsleCharts

/-!
# A finite certificate for all classes and for the absence of stabilizers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Isle

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Mask
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M s z offset fuel mask rem : ℕ}
variable {pool : List ℕ} {W : Finset (Finset ℕ)}
open Symmetry

structure Atlas (N n m : ℕ) (W : Finset (Finset ℕ)) (pool : List ℕ) : Prop where
  large : 5≤n
  ambient : n≤N
  valid : ∀ A∈W, A⊆range N ∧ 0∈A ∧ A.card=n ∧ (labels N A).card=m
  search : beyond pool N n N n (n.choose 2-m) 0 0=false
  includeAll : ∀ w∈pool, ∃ A∈W, ∃ j∈A, (read N w).image (plus N j)=A ∨
    (read N w).image (minus N j)=A
  separate : ∀ A∈W, ∀ B∈W, ∀ j∈B,
    (A.image (plus N j)=B → j=0 ∧ A=B) ∧ A.image (minus N j)≠B

variable (f : Atlas N n m W pool)
include f

theorem Atlas.pos : 0<N := (by decide : 0<5).trans_le (f.large.trans f.ambient)

theorem Atlas.count (hg : IsPrimitiveRoot g N) (ha : A∈W) :
    (grid g A).card=n ∧ (lines (grid g A)).card=m := by
  obtain ⟨hs,-,hc,hl⟩ := f.valid _ ha
  exact ⟨(size hg hs).trans hc,(label_count f.pos hg hs).trans hl⟩

theorem Atlas.first (ha : A∈W) (g : ℂ) : (1:ℂ)∈grid g A :=
  mem_image.mpr ⟨0,(f.valid _ ha).2.1,pow_zero _⟩

theorem Atlas.rigid (hg : IsPrimitiveRoot g N) (ha : A∈W) (hb : B∈W)
    (he : (grid g A).image F=grid g B) : F=AffineEquiv.refl ℝ ℂ ∧ A=B := by
  have hp := f.pos
  have hh : 5≤(grid g A).card := f.large.trans_eq (f.count hg ha).1.symm
  have hf := Brace.member hp (subset hp hg A) hh (he.symm ▸ subset hp hg B :
    (grid g A).image F⊆roots N)
  have hx : F 1∈grid g B := he ▸ mem_image_of_mem F (f.first ha g)
  obtain ⟨j,hj,ht⟩ := mem_image.mp hx
  have hs := f.separate _ ha _ hb _ hj
  have hB := (f.valid _ hb).1
  rcases mem_union.mp hf with hf|hf
  · obtain ⟨x,hr,rfl⟩ := mem_image.mp hf
    rw [rotation_apply (unit_ne (roots_unit hp hr)),mul_one] at ht
    subst x
    rw [spin hp hg] at he
    obtain ⟨rfl,hab⟩ := hs.1 (inject hg (image_subset_iff.mpr
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp))) hB he)
    rw [pow_zero,rotation_one]
    exact ⟨rfl,hab⟩
  obtain ⟨x,hr,rfl⟩ := mem_image.mp hf
  rw [reflection_apply (unit_ne (roots_unit hp hr)),map_one,mul_one] at ht
  subst x
  rw [mirror hp hg (f.valid _ ha).1] at he
  exact (hs.2 (inject hg (image_subset_iff.mpr
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp))) hB he)).elim

end Turn.Isle

end Directions
