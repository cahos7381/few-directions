module

public import Directions.Reduction.MiddleRadius

/-!
# The median windows tile all cuts of an extremal even arrangement
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Median

open scoped Classical
open Wiring Ungar
variable {P Q A B V : Finset ℂ} {x y z p q a b c : ℂ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

def tiles (P : Finset ℂ) (h i : ℕ) := window (2*h) i (amount P h i)

structure Full (P : Finset ℂ) (h : ℕ) : Prop where
  proj : sep P
  nonline : ¬Collinear ℝ (P : Set ℂ)
  pos : 0 < h
  size : P.card = 2*h
  dirs : (slopeSet P).card = 2*h

theorem Sharp.full (H : Sharp P h) (hp : p∈P) : Full (P.erase p) h :=
  ⟨H.sep_del _,H.nonline_del hp,H.pos,H.remaining hp,by rw [H.slopes_del hp,H.dirs]⟩

theorem Full.strict (H : Full P h) (i : ℕ) : amount P h i < h := by
  have he := (H.proj.shift i).large H.proj H.size (le_refl (amount P h i))
  by_contra! hge
  have hle := he.le
  have hh := H.size
  have hn := H.pos
  have aux (x) (hx : x∈P) : near h (amount P h i) (slot P i x) := by
    have := (H.proj.board i).bound x hx
    unfold near
    omega
  have ht := H.proj.line_bound H.nonline (Subset.refl P)
    (i:=i) (fun _ hx _ hy hne => he.edge hx hy hne (aux _ hx) (aux _ hy)) (by omega)
  rw [H.dirs] at ht
  omega

theorem Full.card (H : Full P h) (i : ℕ) : (tiles P h i).card = 2*amount P h i :=
  window_size i (by have := H.strict i;omega)

theorem Full.sub (H : Full P h) (i : ℕ) : tiles P h i ⊆ range (2*h) := by
  intro s hs
  obtain ⟨t,_,rfl⟩ := mem_image.mp hs
  exact mem_range.mpr (Nat.mod_lt _ (by have := H.pos;omega))

theorem Full.reach (H : Full P h) (hi : i<2*h) (hs : s∈tiles P h i) :
    ∃ r, Band P h (slot P s) i (r+1) := by
  unfold tiles at hs
  rw [←H.dirs] at hi hs
  exact H.proj.reach H.size hi le_rfl (by rw [H.dirs];have := H.strict i;omega) hs

theorem Full.unique (H : Full P h) (hi : i<2*h) (hj : j<2*h)
    (hs : s∈tiles P h i) (ht : s∈tiles P h j) : i=j := by
  obtain ⟨r,hr⟩ := H.reach hi hs
  obtain ⟨k,hk⟩ := H.reach hj ht
  exact hr.unique hk (H.proj.board s) H.size

theorem Full.tiling (H : Full P h) : (range (2*h)).biUnion (tiles P h) = range (2*h) := by
  have hd : (↑(range (2*h)) : Set ℕ).PairwiseDisjoint (tiles P h) := by
    intro i hi j hj hne
    exact disjoint_left.mpr (fun _ hs ht =>
      hne (H.unique (mem_range.mp hi) (mem_range.mp hj) hs ht))
  have hc := H.proj.cover H.size
  rw [H.dirs] at hc
  apply eq_of_subset_of_card_le (biUnion_subset.mpr (fun i _ => H.sub i))
  rw [card_biUnion hd,card_range]
  simp_rw [H.card,←mul_sum]
  omega

end Median

end Directions
