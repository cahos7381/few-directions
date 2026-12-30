/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.TailRepresentation

/-!
# Invariance of the coefficient test under space and time recentering
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

open Directions.LatticeGap

variable {K : Type*} [Field K] [NumberField K] {σ : K →ₐ[ℚ] ℝ}
  {g g' : Grid ℤ} {Q : ℤ → K × K} {v u v' u' : ℤ → ℝ}
  {C : Chart} {t : ℂ} {k N : ℕ} {p w : Window}

def readable (σ : K →ₐ[ℚ] ℝ) (g : Grid ℤ) (v u : ℤ → ℝ) (k N : ℕ) (w : Window) : Prop :=
  ∀ x y z : ℤ, inside g k w x → inside g k w y → inside g k w z →
    det (v x,u x) (v y,u y) (v z,u z) ≠ 0 → ∀ l, inside g k w l →
    ∃ a b, Outside N a ∧ Outside N b ∧
      spans (σ a) (σ b) (v x,u x) (v y,u y) (v z,u z) (v l,u l)

theorem Represents.read (h : Represents σ Q v u C t) (k N : ℕ) (w : Window) :
    Fits g Q k N w ↔ readable σ g v u k N w := by
  have hd (x y z : ℤ) :
      det (v x,u x) (v y,u y) (v z,u z) ≠ 0 ↔ det (Q x) (Q y) (Q z) ≠ 0 := by
    change Directions.turn (point v u x) (point v u y) (point v u z) ≠ 0 ↔ _
    rw [h.turn,mul_ne_zero_iff, and_iff_right C.inv, map_ne_zero_iff σ σ.injective]
  simp only [Fits,readable,h.span,hd]

structure Motion (g g' : Grid ℤ) (v u v' u' : ℤ → ℝ) (p : Window) (e : ℤ ≃ ℤ)
    (s b : ℝ) : Prop where
  rank : ∀ j i, g'.rank j (e i) = g.rank (p.1+j) i - p.2
  speed : ∀ i, v' (e i) = v i
  position : ∀ i, u' (e i) = u i - s*v i + b

variable {e : ℤ ≃ ℤ} {s b : ℝ}

theorem Motion.inside_iff (h : Motion g g' v u v' u' p e s b) (i : ℤ) :
    inside g' k w (e i) ↔ inside g k (p+w) i := by
  simp only [inside,mem_Icc,h.rank,Prod.fst_add,Prod.snd_add]
  omega

theorem Motion.span_iff (h : Motion g g' v u v' u' p e s b) (i j l r : ℤ) (α β : ℝ) :
    spans α β (v' (e i),u' (e i)) (v' (e j),u' (e j))
      (v' (e l),u' (e l)) (v' (e r),u' (e r)) ↔
    spans α β (v i,u i) (v j,u j) (v l,u l) (v r,u r) := by
  simp only [spans,h.speed,h.position,affine]
  apply and_congr_right
  intro hv
  constructor <;> intro hu
  · linear_combination hu + s*hv
  linear_combination hu - s*hv

theorem Motion.read_iff (h : Motion g g' v u v' u' p e s b) (σ : K →ₐ[ℚ] ℝ)
    (k N : ℕ) (w : Window) :
    readable σ g v u k N (p+w) ↔ readable σ g' v' u' k N w := by
  have hd (i j l : ℤ) : det (v' (e i),u' (e i)) (v' (e j),u' (e j))
      (v' (e l),u' (e l)) = det (v i,u i) (v j,u j) (v l,u l) := by
    simp only [det,h.speed,h.position]
    ring
  constructor
  · intro hh i j l hi hj hl hne r hr
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    obtain ⟨l,rfl⟩ := e.surjective l
    obtain ⟨r,rfl⟩ := e.surjective r
    obtain ⟨a,b,ha,hb,hab⟩ := hh i j l ((h.inside_iff i).mp hi) ((h.inside_iff j).mp hj)
      ((h.inside_iff l).mp hl) (by rwa [hd] at hne) r ((h.inside_iff r).mp hr)
    exact ⟨a,b,ha,hb,(h.span_iff ..).mpr hab⟩
  intro hh i j l hi hj hl hne r hr
  obtain ⟨a,b,ha,hb,hab⟩ := hh (e i) (e j) (e l) ((h.inside_iff i).mpr hi)
    ((h.inside_iff j).mpr hj) ((h.inside_iff l).mpr hl) (by rwa [hd])
     (e r) ((h.inside_iff r).mpr hr)
  exact ⟨a,b,ha,hb,(h.span_iff ..).mp hab⟩

end Directions.BandGap.Lift.Tail
