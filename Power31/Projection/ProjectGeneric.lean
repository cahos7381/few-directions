/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Projection.ProjectConverse
public import Power31.Box.BoxTests

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.AffineConic

/-!
A single affine projection can be chosen to preserve all nonzero pair
differences, all genuine nonparallelisms and the failure of the conic
test on every subset for which some view fails it.
-/

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Finset E}
  {x y : E →ᵃ[ℝ] ℝ}

def cross {ι R : Type*} [CommRing R] (f g : ι → R) (a b c d : ι) : R :=
  (f b-f a)*(g d-g c) - (f d-f c)*(g b-g a)

structure Generic (S : Finset E) (x y : E →ᵃ[ℝ] ℝ) : Prop where
  clean : Set.InjOn x (↑S : Set E)
  parallel : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, cross x y a b c d = 0 →
    ∀ f g : E →ᵃ[ℝ] ℝ, cross f g a b c d = 0
  conic : ∀ T ⊆ S, OnConic (T.image (picture x y)) → Universal T

theorem Generic.mono {T : Finset E} (h : Generic S x y) (hs : T ⊆ S) :
    Generic T x y :=
  ⟨h.clean.mono (coe_subset.mpr hs),
    fun a ha b hb c hc d hd => h.parallel a (hs ha) b (hs hb) c (hs hc) d (hs hd),
    fun U hu => h.conic U (hu.trans hs)⟩

theorem Generic.inj (h : Generic S x y) : Set.InjOn (picture x y) (↑S : Set E) :=
  fun _ ha _ hb he => h.clean ha hb (congrArg Complex.re he)

namespace Specialize

open MvPolynomial

variable {E I : Type} [AddCommGroup E] [Module ℝ E] (b : Module.Basis I ℝ E)

abbrev Vars (I : Type*) := Bool × Option I
abbrev Params (I : Type*) := Vars I → ℝ

def symbol (i : Bool) (p : E) : MvPolynomial (Vars I) ℝ :=
  (b.repr p).sum (fun j c => C c * X (i,some j)) + X (i,none)

def form (s : Params I) (i : Bool) : E →ᵃ[ℝ] ℝ :=
  (b.constr ℝ (fun j => s (i,some j))).toAffineMap + AffineMap.const ℝ E (s (i,none))

theorem read (s : Params I) (i : Bool) : eval s ∘ symbol b i = form b s i := by
  ext p
  change eval s (symbol b i p) = b.constr ℝ (fun j => s (i,some j)) p + s (i,none)
  simp [symbol,Module.Basis.constr_apply,Finsupp.sum]

theorem arbitrary (f g : E →ᵃ[ℝ] ℝ) :
    ∃ s : Params I, form b s false = f ∧ form b s true = g := by
  let k (i : Bool) := if i then g else f
  let s : Params I := fun (i,t) => match t with
    | none => k i 0
    | some j => ((b.constr ℝ).symm (k i).linear) j
  have h (i : Bool) : form b s i = k i := by
    ext p
    change b.constr ℝ ((b.constr ℝ).symm (k i).linear) p + k i 0 = k i p
    rw [LinearEquiv.apply_symm_apply,add_comm,← value_add,zero_add]
  exact ⟨s,h false,h true⟩

def delta (p : E × E) := symbol b false p.1 - symbol b false p.2

def wedge (p : E × E × E × E) :=
  cross (symbol b false) (symbol b true) p.1 p.2.1 p.2.2.1 p.2.2.2

def check (T : Finset E) := Box.test T (symbol b false) (symbol b true)

theorem read_delta (s : Params I) (a c : E) :
    eval s (delta b (a,c)) = form b s false a - form b s false c := by
  rw [delta,map_sub]
  exact congrArg₂ (· - ·) (congrFun (read b s false) a) (congrFun (read b s false) c)

theorem read_wedge (s : Params I) (a c d e : E) :
    eval s (wedge b (a,c,d,e)) = cross (form b s false) (form b s true) a c d e := by
  have hv (i p) : eval s (symbol b i p) = form b s i p := congrFun (read b s i) p
  simp only [wedge,cross,map_sub,map_mul,hv]

theorem read_check (s : Params I) (T : Finset E) :
    eval s (check b T) = 0 ↔ OnConic (T.image (picture (form b s false) (form b s true))) := by
  rw [check,Box.test_eval,read,read]
  exact Box.test_iff T (picture (form b s false) (form b s true))

theorem specialize (S : Finset E) :
    ∃ s : Params I, Generic S (form b s false) (form b s true) := by
  let L := (S ×ˢ S).image (delta b)
  let W := (S ×ˢ S ×ˢ S ×ˢ S).image (wedge b)
  let C := S.powerset.image (check b)
  obtain ⟨s,hs⟩ := Box.avoid (L ∪ W ∪ C)
  refine ⟨s,?_,?_,?_⟩
  · intro a ha c hc he
    have hm : delta b (a,c) ∈ L := mem_image.mpr ⟨_,mem_product.mpr ⟨ha,hc⟩,rfl⟩
    have h := hs _ (mem_union_left _ (mem_union_left _ hm)) (by rw [read_delta,he,sub_self])
    apply via_dual
    intro l
    obtain ⟨t,ht,_⟩ := arbitrary b l.toAffineMap 0
    have hh := h t
    rw [read_delta,ht,sub_eq_zero] at hh
    exact hh
  · intro a ha c hc d hd e he hh f g
    have hm : wedge b (a,c,d,e) ∈ W := mem_image.mpr ⟨_,mem_product.mpr ⟨ha,
      mem_product.mpr ⟨hc,mem_product.mpr ⟨hd,he⟩⟩⟩,rfl⟩
    obtain ⟨t,ht,ht'⟩ := arbitrary b f g
    have h := hs _ (mem_union_left _ (mem_union_right _ hm)) (by rwa [read_wedge]) t
    rwa [read_wedge,ht,ht'] at h
  intro T ht he f g
  have hm : check b T ∈ C := mem_image_of_mem _ (mem_powerset.mpr ht)
  obtain ⟨t,ht,ht'⟩ := arbitrary b f g
  have h := hs _ (mem_union_right _ hm) ((read_check b s T).mpr he) t
  rwa [read_check,ht,ht'] at h

end Specialize

theorem exists_generic {E : Type} [AddCommGroup E] [Module ℝ E] (S : Finset E) : ∃ x y : E →ᵃ[ℝ] ℝ, Generic S x y := by
  obtain ⟨s,h⟩ := Specialize.specialize (Module.Free.chooseBasis ℝ E) S
  exact ⟨_,_,h⟩

end Directions.BandGap.Lift.AffineConic
