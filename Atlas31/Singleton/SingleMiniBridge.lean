/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Singleton.SingleMiniRows
public import Atlas31.Singleton.SingleMiniCoefficients

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ScaledFan

open IndexedSpokes

variable {P : Finset ℂ} (C : ScaledFan P)

theorem mini_nonrow (ht : C.T=1) (hd : ∀ i : ℤ, C.indexed.d i=1)
    (hn : ¬Tricolumnar P) (l : ℤ) :
    ¬Tricolumnar (miniShape C.indexed.s (C.indexed.window l)) := by
  obtain ⟨F,hF⟩ := C.mini_image ht hd l
  rintro ⟨G,r,m,n,hr,hG⟩
  refine hn ⟨F.trans G,r,m,n,hr,?_⟩
  change P.image (G ∘ F) = _
  rw [←image_image,hF]
  exact hG

/-- Finite reduction for every symmetric singleton fan, including the short
cycles of length three and four. -/
theorem single_listed_of_starts (M : MiniStarts) (h : Critical P) (hs : 3≤C.s)
    (ht : C.T=1) (hd : ∀ i : ℤ, C.indexed.d i=1) (hf : ¬FourFamilies P) :
    Atlas.Listed Atlas.singles P := by
  have nr : ¬Tricolumnar P := fun hr => hf (Or.inl (Or.inr (Or.inr hr)))
  have np : ¬PolygonWithCenter P := fun hp => hf (Or.inr hp)
  by_cases hb : 9 ≤ C.s
  · exact ((C.singleton_models h hb hd).elim nr np).elim
  rcases hs.eq_or_lt with he|he
  · rcases C.indexed.three_single he.symm ht hd with hc|⟨i,hi⟩
    · exact (np (C.constant_polygon h ht hd ⟨1,zero_lt_one,hc⟩)).elim
    exact (nr (C.mini_rows ht hd hi (Or.inl he.symm))).elim
  have H : C.indexed.MiniContext := ⟨show 4 ≤ C.s by omega,show C.s ≤ 8 by omega,
    ht,hd,fun i hh => nr (C.four_points h ht hs i (hd _) (hd _) (hd _) (hd _) hh.1 hh.2),
    C.mini_nonrow ht hd nr⟩
  rcases H.reduce M with ⟨l,hl⟩|hc|⟨h₄,i,hi⟩
  · exact C.mini_listed H hl
  · exact (np (C.constant_polygon h ht hd hc)).elim
  exact (nr (C.mini_rows ht hd hi.1 (Or.inr ⟨h₄,hi.2⟩))).elim

end ScaledFan

end Directions.Critical
