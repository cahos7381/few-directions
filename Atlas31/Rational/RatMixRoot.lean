/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Rational.RatMixTree
public import Atlas31.Rational.RatMixAttach
public import Critical31.Graph.CriticalMixedRadii

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open IndexedSpokes.RatWindow

namespace MixCert.Catalog

/-! An additional radius on the first ray uses the three possible geometric
relations in MixedFacts.long_init. The branches thereafter are ordinary trees. -/

variable {m : List ℕ} {w : Atlas.Chart} {f : ℕ → ℕ → V}
  {A : List Atlas.Spec} {b : ℕ} {p : V}

theorem third_complete (H : MixedFacts [3,1,1] w false) (hz : (f 2 0).At (w 2 0))
    (hb : 2 ≤ b) (hb' : b < 3) (hf : ∀ a, a < b → (f 0 a).At (w 0 a)) :
    ∃ p ∈ radii f b, p.At (w 0 b) := by
  have hi := H.horizontal b hb'
  have h₀ (p : V) (hp : p.At (w 0 b)) : larger p (f 0 (b-1)) = true :=
    larger_complete hp (hf _ (by omega)) (H.radii _ _ (by omega) hb')
  rcases H.long_init (by decide) rfl b hb hb' with h|⟨a,ha,h⟩|⟨hne,h⟩
  · have hp := axisBase_sound hz h hi
    exact ⟨_,List.mem_filter.mpr ⟨List.mem_cons_self,h₀ _ hp⟩,hp⟩
  · have hp := axisNext_sound hz (hf _ ha) h hi
    exact ⟨_,List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩)),h₀ _ hp⟩,hp⟩
  have hp := axisFixed_sound hz hne h hi
  exact ⟨_,List.mem_filter.mpr ⟨List.mem_cons_of_mem _ List.mem_cons_self,h₀ _ hp⟩,hp⟩

theorem third_fit (F : Fits [2,1,1] w f) (hp : p.At (w 0 2)) :
    Fits [3,1,1] w (push f 0 2 p) := by
  intro i a hi ha
  have hh : i<3 := hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · have hl : a<3 := ha
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl
    · exact F 0 0 (by decide) (by decide)
    · exact F 0 1 (by decide) (by decide)
    exact hp
  · exact F 1 a (by decide) ha
  exact F 2 a (by decide) ha

theorem three_prefix (H : MixedWindow m w false) (h₀ : n m 0=3) (h₁ : n m 1=1)
    (hl : 3 ≤ m.length) : Active [3,1,1] m := by
  refine ⟨⟨by decide,hl,?_,?_,?_⟩,h₀.symm⟩
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> decide
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact h₀.ge
    · exact h₁.ge
    exact H.pos _ hl
  intro i hi hh
  simp only [List.length_cons,List.length_nil] at hh
  rw [show i=1 by omega]
  exact h₁.symm

def threeCheck (A : List Atlas.Spec) (f : ℕ → ℕ → V) (t : List (V × Tree)) : Bool :=
  (radii f 2).all (fun p => t.any (fun q => p.matchesAt q.1)) &&
  t.all (fun q => verify A 20 [3,1,1] (push f 0 2 q.1) q.2)

theorem three_sound (H : Atlas.Complete m w) (ha : Active [3,1,1] m) (F : Fits [2,1,1] w f)
    {t : List (V × Tree)} (hc : threeCheck A f t = true) :
    Atlas.Listed A (Atlas.shape m w) := by
  obtain ⟨p,hp,hx⟩ := third_complete (H.window.sub _ ha.toMixedPrefix) (F 2 0 (by decide) (by decide))
    le_rfl (by decide) (fun a h => F 0 a (by decide) h)
  simp only [threeCheck,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at hc
  obtain ⟨q,hm,h₁⟩ := hc.1 p hp
  exact verify_sound H ha (third_fit F (hx.transfer h₁)) (hc.2 q hm)

end MixCert.Catalog

end Directions.Critical
