/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeProfile

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Free

open Real Fibres Label IntermediateField
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {d r k : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}

def cost (d r : ℕ) : ℝ := (r:ℝ)*d^(d-1)/d.factorial

def value (d k e : ℕ) : ℝ := ((e:ℝ)/k)^d*log k/log (log k)

theorem Axes.estimate (h : Axes T p z q) (ha : 2≤A.card) (hn : ¬Flat T) :
    Label.Estimate d (rank T p z q) 4 A.card (excess A T) := by
  obtain ⟨v,hv,_,hi⟩ := selection T p z q
  choose f hf hg using h.realized
  have hh := (h.samples_move ha).2
  let frame : Label.Frame q v A 4 (excess A T) :=
    ⟨h.independent,hi,fun j => hh _ (hv j),Inactive.images A T p,h.base,h.target ha,
      fun i => (chart p (f i)).2,by
        intro i x hx
        refine mem_biUnion.mpr ⟨_,mem_image_of_mem (chart p) (hf i),?_⟩
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨_,hu,by simp [act,chart,hg]⟩⟩
  exact frame.estimate h.pos (h.positive hn)

/-- The lower bound only requires an independent subset of the relative heights. -/
theorem uniform_lower (hd : 0<d) (hr : 0<r) {a : ℝ} (ha : a<cost d r) :
    ∀ᶠ k : ℕ in atTop, ∀ {T : Finset Point} {p z : Point} {q : Fin d → ℂ},
    Axes T p z q → ¬Flat T → rank T p z q = r →
    ∀ A : Finset ℂ, A.card=k → a < value d k (excess A T) := by
  filter_upwards [eventually_ge_atTop 2,Label.sharp (C:=4) hd hr ha] with
    k hk hh T p z q h hn he A hA
  have hu := h.estimate (A:=A) (by omega) hn
  rw [hA,he] at hu
  exact hh _ hu


end Free

end Levels

end ComplexGap

end Directions.Critical
