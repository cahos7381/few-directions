module

public import Addenda.Angles.AtlasMotion
public import Mathlib.Analysis.Real.Cardinality

/-!
# One affine chart separates all distinct sites of countably many labeled lists
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Atlas

open scoped Classical
open Gauge Parcel
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

open Filter
open scoped Topology
variable {α : Type} {F : Filter α} {w : α → ι → ℂ} {g : α → ι → ℂ}

def generic (S : Finset ι) (x y : ι → ℂ) (a : ℂ) :=
  ∀ i∈S, ∀ j∈S, shear x y a i=shear x y a j → y i=y j

theorem generic.of_avoid (h : ∀ i∈S, ∀ j∈S, (x j-x i)/(y i-y j) ≠ a) :
    generic S x y a := by
  intro i hi j hj he
  by_contra hn
  apply h i hi j hj
  apply (div_eq_iff (sub_ne_zero.mpr hn)).mpr
  unfold shear at he
  linear_combination -he

theorem generic.shear_sep (ha : generic S x y a) (hp : separate S x y) :
    Set.InjOn (shear x y a) ↑S := by
  intro i hi j hj he
  have hh := ha i hi j hj he
  exact hp i hi j hj (by simpa [shear,hh] using he) hh

theorem generic.chart (ha : generic S x y a) (hp : spans S x y) :
    Chart S (shear x y a) y := by
  obtain ⟨i,hi,j,hj,k,hk,hh⟩ := hp
  exact ⟨⟨i,hi,j,hj,k,hk,by rwa [shear_wedge]⟩,ha⟩

theorem many_generic [Countable α] (S : Finset ι) (w g : α → ι → ℂ) :
    ∃ a, ∀ b, generic S (w b) (g b) a := by
  let _ : Uncountable ℂ := (show Function.Injective (fun r : ℝ => (r:ℂ)) from
    fun _ _ h => ofReal_injective h).uncountable
  let f : α × ↥S × ↥S → ℂ := fun (b,i,j) =>
    (w b j-w b i)/(g b i-g b j)
  have ht : Set.range f ≠ Set.univ := fun he =>
    Set.not_countable_univ (α:=ℂ) (he ▸ Set.countable_range f)
  obtain ⟨a,ha⟩ := (Set.ne_univ_iff_exists_notMem _).mp ht
  exact ⟨a,fun b => generic.of_avoid fun i hi j hj he =>
    ha ⟨(b,⟨i,hi⟩,⟨j,hj⟩),he⟩⟩

theorem simultaneous [Countable α] (S : Finset ι) (x y : ι → ℂ) (w g : α → ι → ℂ) :
    ∃ a, generic S x y a ∧ ∀ b, generic S (w b) (g b) a := by
  obtain ⟨a,ha⟩ := many_generic S (fun b : Option α => b.elim x w)
    (fun b : Option α => b.elim y g)
  exact ⟨a,ha none,fun b => ha (some b)⟩

theorem follow_shear (hx : follows S w x F) (hy : follows S g y F) (a : ℂ) :
    follows S (fun b => shear (w b) (g b) a) (shear x y a) F :=
  fun i hi => (hx i hi).add ((hy i hi).const_mul a)

theorem limit [Countable α] (hc : spans S x y)
    (hx : follows S w x F) (hy : follows S g y F)
    (hp : ∀ᶠ a in F, Proper S (w a) (g a))
    (hm : ∃ᶠ a in F, 2*(rays S (w a) (g a)).card+2 < 3*S.card) :
    separate S x y := by
  obtain ⟨a,ha,hv⟩ := simultaneous S x y w g
  have h₁ : ∀ᶠ b in F, Clean S (shear (w b) (g b) a) (g b) :=
    hp.mono fun b h => ⟨(hv b).shear_sep h.sep,(h.shear a).gen⟩
  have h₂ : ∃ᶠ b in F, 2*(dirs S (shear (w b) (g b) a) (g b)).card+2 < 3*S.card := by
    refine (hm.and_eventually hp).mono ?_
    rintro b ⟨hb,h⟩
    rwa [←finite_chart ((hv b).shear_sep h.sep),h.shear_card]
  have hh := no_collision (ha.chart hc) (follow_shear hx hy a) hy h₁ h₂
  intro i hi j hj he he'
  exact hh hi hj (by simp [shear,he,he'])

end Atlas

end Directions
