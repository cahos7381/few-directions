module

public import Addenda.Limits.TraceOrderLeast

/-!
# Finiteness of classes and the short-order obstruction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Frequency

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
  {n m i j k l h N J M : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {R : Finset ℂ → Prop} {ι : Type} {a : ι} {f : ι → ℝ}
variable {B : Set ℕ} {d e b r : ℕ}
open Cardinal

def member (n : ℕ) (R : Finset ℂ → Prop) (P : Finset ℂ) :=
  P.card=n ∧ OnEllipse P ∧ Set.InjOn Complex.re (P : Set ℂ) ∧ R P

def catalog (n : ℕ) (R : Finset ℂ → Prop) :=
  {C : Set (Finset ℂ) | ∃ P,member n R P ∧ affineClass P=C}

def freeCatalog (n : ℕ) (R : Finset ℂ → Prop) :=
  {C : Set (Finset ℂ) | ∃ P,member n R P ∧ Moduli.Escapes P ∧ affineClass P=C}

def wide (n : ℕ) (R : Finset ℂ → Prop) :=
  ∃ P,member n R P ∧ ¬Ranging.short P

def fullSize (n : ℕ) (R : Finset ℂ → Prop) :=
  Cardinal.mk (freeCatalog n R)=𝔠 ∧ Cardinal.mk (catalog n R)=𝔠

theorem free_sub : freeCatalog n R⊆catalog n R := by
  rintro _ ⟨P,hp,_,rfl⟩
  exact ⟨P,hp,rfl⟩

theorem catalog_upper (n : ℕ) (R : Finset ℂ → Prop) : Cardinal.mk (catalog n R)≤𝔠 := by
  have hs : catalog n R⊆Set.range affineClass := by
    rintro _ ⟨P,_,rfl⟩
    exact ⟨P,rfl⟩
  exact (mk_le_mk_of_subset hs).trans (mk_range_le.trans
    (by rw [mk_finset_of_infinite,mk_complex]))

theorem catalog_finite (hw : ¬wide n R) : (catalog n R).Finite := by
  let B := (range (tinyCost n+1)).biUnion fun M => (roots M).powerset.image affineClass
  refine (finite_toSet B).subset ?_
  rintro _ ⟨P,hp,rfl⟩
  obtain ⟨M,_,hb,F,hF⟩ : Ranging.short P := by_contra fun hh => hw ⟨P,hp,hh⟩
  rw [hp.1] at hb
  exact mem_biUnion.mpr ⟨M,mem_range.mpr (by omega),
    mem_image.mpr ⟨_,mem_powerset.mpr hF,affineClass_image F P⟩⟩

theorem wide.size (hw : wide n R) (hr : stable R) (hn : 5≤n) : fullSize n R := by
  obtain ⟨P,⟨rfl,he,hx,hp⟩,hh⟩ := hw
  have hs : escaping P⊆freeCatalog P.card R := by
    rintro _ ⟨U,D,o,hq,hm,rfl⟩
    exact ⟨_,⟨card_image_of_injOn o.inj,hq,o.new.sep,hr hp o hq⟩,hm,rfl⟩
  have hl := (Ranging.size he hx hn hh).1.ge.trans (mk_le_mk_of_subset hs)
  have hh' := mk_le_mk_of_subset (free_sub (n:=P.card) (R:=R))
  have hu := catalog_upper P.card R
  exact ⟨le_antisymm (hh'.trans hu) hl,le_antisymm hu (hl.trans hh')⟩

end Turn.Frequency

end Directions
