module

public import Directions.Conic.WireBranch

/-!
# Selecting one long segment suitable for the sweep
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {Q : ℕ → ℂ} {H : Coeff} {u₁ v₁ : Quad ℝ} {F : ℕ → ℝ}

open Pencil

theorem Distinct.size (h : Distinct X Q n) : n+1≤X.card := by
  rw [←card_range (n+1)]
  exact card_le_card_of_injOn Q
    (fun _ hi => h.mem _ (Nat.le_of_lt_succ (mem_range.mp hi)))
    (fun _ hi _ hj => h.sep _ (Nat.le_of_lt_succ (mem_range.mp hi))
      _ (Nat.le_of_lt_succ (mem_range.mp hj)))

theorem Distinct.shift (h : Distinct X Q n) (hs : s+m≤n) : Distinct X (win Q s) m :=
  ⟨fun i hi => h.mem (s+i) (by omega),fun i hi j hj he =>
    Nat.add_left_cancel (h.sep (s+i) (by omega) (s+j) (by omega) he)⟩

theorem Sorted.shift (h : Sorted F n) (hs : s+m≤n) : Sorted (win F s) m :=
  fun i j hij hj => h (s+i) (s+j) (by omega) (by omega)

theorem Sorted.mono (h : Sorted F n) (i j : ℕ) (hij : i≤j) (hj : j≤n) : F i≤F j := by
  rcases hij.eq_or_lt with rfl|hl
  · exact le_rfl
  exact (h _ _ hl hj).le

namespace Regular
variable (hP : Regular P)
include hP

theorem extract (hx : Full P X) (hp : p∈X) (hq : Distinct X Q n)
    (hne : ∀ i≤n, Q i≠p) (ho : Sorted (slope p ∘ Q) n)
    (hm : 2≤m) (hn : 17*m≤n) :
    ∃ s, s+m≤n ∧ Runs (win Q s) m ∧ ∃ f, Follows P X (win Q s) m f := by
  obtain ⟨H,hh,he⟩ := hx.equation
  have hz (p) (hp : p∈X) : eval p H=0 := (mem_filter.mp (he ▸ hp : p∈locus P H)).2
  obtain ⟨s,hs,hv,hd,hl,hw⟩ :=
    four_signs (den H) (trackDiag (num H p) (den H)) (trackSlope (num H p) (den H))
      (Pencil.vertical H p) hn ho.mono
  let F := win (slope p ∘ Q) s
  let R := win Q s
  have hq' := hq.shift hs
  have ho' : Sorted F m := ho.shift hs
  have hn' := hq.size
  have h₀ : (den H).eval (F 0)≠0 := by
    intro he'
    have hs' (i) (hi : i≤m) : (den H).eval (F i)=0 :=
      by_contra fun h => (hv _ hi).nz.mpr h he'
    have he := quadratic_vanish (a:=H 2) (b:=H 1) (c:=H 0)
      (ho' 0 1 (by decide) (by omega)).ne
      (ho' 0 2 (by decide) hm).ne (ho' 1 2 (by decide) hm).ne he'
      (hs' 1 (by omega)) (hs' 2 hm)
    exact leading hh (hP.gen.mono hx.sub) hz (by omega) he.1 he.2.1 he.2.2
  have hv' (i) (hi : i≤m) : (den H).eval (F i)≠0 := (hv _ hi).nz.mp h₀
  have ht (i) (hi : i≤m) := pencil_eq (hz _ hp) (hz _ (hq'.mem _ hi))
    (hP.re_ne (hx.sub (hq'.mem _ hi)) (hx.sub hp) (hne (s+i) (by omega)))
  refine ⟨s,hs,runs_of_order ?_ ho' hv hd hl (fun i hi => ⟨hv' _ hi,(ht i hi).1⟩),
    one_branch hh he hP.sep (by omega) (by omega) hq' ?_⟩
  · exact fun i j hij hj => hP.re_ne (hx.sub (hq'.mem i (by omega))) (hx.sub (hq'.mem j hj))
      (hq'.ne hij hj).symm
  intro i hi
  have heq (j) (hj : j≤m) :
      dy H (R j)=(Pencil.vertical H p).eval (F j)/(den H).eval (F j) :=
    (eq_div_iff (hv' j hj)).mpr (ht _ hj).2
  change Same (dy H (R 0)) (dy H (R i))
  rw [heq _ (by omega),heq i hi]
  exact (hw i hi).div (hv i hi)

end Regular

end Wiring

end Directions
