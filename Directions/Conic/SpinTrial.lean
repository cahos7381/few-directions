module

public import Directions.Conic.SpinLimit

/-!
# A common test for boundary examples on a regular polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid Phase
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}

def FitsOrder (P : Finset ℂ) (h : ℕ) := ∃ F : PlaneMap, P.image F⊆roots h

def ExactOrder (P : Finset ℂ) (h : ℕ) :=
  0<h ∧ ∀ j, 0<j → (FitsOrder P j ↔ h∣j)

def Realized (n m u h : ℕ) :=
  ∃ P : Finset ℂ, P.card=n ∧ OnEllipse P ∧ Set.InjOn Complex.re ↑P ∧
    (lines P).card=m ∧ vacancies P 0=u ∧ ExactOrder P h

theorem FitsOrder.more (he : FitsOrder P h) (hh : 0<h) (hj : 0<j) (hd : h∣j) :
    FitsOrder P j := by
  obtain ⟨F,hF⟩ := he
  obtain ⟨i,rfl⟩ := hd
  refine ⟨F,fun x hx => ?_⟩
  rw [mem_roots hj,pow_mul,(mem_roots hh).mp (hF hx),one_pow]

theorem ExactOrder.fits (he : ExactOrder P h) : FitsOrder P h :=
  (he.2 _ he.1).mpr (dvd_refl _)

theorem ExactOrder.min (he : ExactOrder P h) (hj : 0<j) (hf : FitsOrder P j) : h≤j :=
  Nat.le_of_dvd hj ((he.2 _ hj).mp hf)

def Obstruction (n m : ℕ) :=
  ∃ P : Finset ℂ, P.card=n ∧ OnEllipse P ∧ Set.InjOn Complex.re ↑P ∧
    (lines P).card=m ∧ vacancies P 0=2 ∧ ¬∃ F : PlaneMap, P.image F⊆roots m

structure Trial (S : Finset ℂ) (g : ℂ) (h n m r : ℕ) : Prop where
  sub : S⊆roots h
  size : S.card=n
  count : (codes S).card=m
  one : 1∈S
  next : g∈S
  pair : (loose S (g^r)).card+(loose S (g^(r+1))).card≤2

theorem realize_trial (hn : 5≤n) (hh : n≤h)
    (ht : ∀ g : ℂ, IsPrimitiveRoot g h → ∃ S, Trial S g h n m r) :
    Realized n m 2 h := by
  obtain ⟨Q,F,a,b,f⟩ := obtain_scale (show 5≤h by omega)
  obtain ⟨w,L,hw⟩ := f.align r
  obtain ⟨S,hS⟩ := ht (jump F a b) f.primitive
  let P := S.image L.symm
  have he : P.image L=S := change_affine _ _
  have hu : UnitSet S := fun _ hx => roots_unit f.pos (hS.sub hx)
  have hc : P.card=n := by rw [←card_image_of_injective P L.injective,he,hS.size]
  refine ⟨P,hc,⟨L,fun _ hx => hu _ (he.subset (mem_image_of_mem _ hx))⟩,
    (hw.regular (he.subset.trans hS.sub)).sep,?_,
    restriction hw he hS.sub (by rw [hS.size];omega) hS.pair,?_⟩
  · rw [card_lines,←card_codes_affine L P,he,hS.count]
  have hv : FitsOrder P h := ⟨L,he.subset.trans hS.sub⟩
  refine ⟨f.pos,fun j hp => ⟨?_,hv.more f.pos hp⟩⟩
  rintro ⟨G,hG⟩
  have hh' : S.image (L.symm.trans G)⊆roots j := by
    unfold P at hG
    rw [image_image] at hG
    exact hG
  exact need_factor hp (by rw [hS.size];omega) hu f.primitive hS.one hS.next hh'

theorem Realized.obstruction (he : Realized n m 2 h) (hp : 0<m) (hm : m<h) :
    Obstruction n m := by
  obtain ⟨P,hc,hq,hs,hd,hu,hg⟩ := he
  exact ⟨P,hc,hq,hs,hd,hu,fun hf => hm.not_ge (hg.min hp hf)⟩

end Turn

end Directions
