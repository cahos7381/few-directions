/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Assembly.SporadicList
public import Atlas31.Assembly.AtlasMixed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Reduction of the sporadic classification to windows of at most eight
singletons in a half-turn. All mixed and noncentral cases are closed. -/

open Atlas
variable {P Q : Finset ℂ}

theorem Atlas.Listed.is_sporadic (h : Listed specs P) : Sporadic P := by
  obtain ⟨X,hX,h⟩ := h.to_catalogue
  exact ⟨X,List.mem_append_left _ hX,h⟩

theorem AsymmetricModels.is_sporadic (h : AsymmetricModels P) : Sporadic P := by
  obtain ⟨X,hX,h⟩ := h
  exact ⟨X,List.mem_append_right _ hX,h⟩

/-- The remaining finite case. Reducing to this predicate does not assume
that a list of examples already exhausts the symmetric cases. -/
def ShortSingles : Prop := ∀ {P : Finset ℂ} (C : ScaledFan P), Critical P →
  3 ≤ C.s → C.s ≤ 8 → C.T=1 → (∀ i : ℤ, C.indexed.d i=1) →
  ¬FourFamilies P → Listed singles P

theorem ScaledFan.remaining (C : ScaledFan P) (h : Critical P)
    (hf : ¬FourFamilies P) (ha : ¬Sporadic P) :
    3 ≤ C.s ∧ C.s ≤ 8 ∧ C.T=1 ∧ ∀ i : ℤ, C.indexed.d i=1 := by
  rcases C.two.eq_or_lt with he|hs
  · exact (hf (Or.inl ((C.two_models he.symm).imp_right Or.inl))).elim
  rcases C.scale.eq_or_lt with ht|ht
  · by_cases hd : ∃ i : ℤ, 1 < C.indexed.d i
    · exact (ha (C.multiple_listed h hs ht.symm hf hd).is_sporadic).elim
    push Not at hd
    have hu (i : ℤ) := le_antisymm (hd i) (C.indexed.d_pos i)
    refine ⟨hs,?_,ht.symm,hu⟩
    by_contra! hw
    exact hf ((C.singleton_models h hw hu).imp_left (fun u => Or.inr (Or.inr u)))
  exact (ha (C.asymmetric_models ht).is_sporadic).elim

theorem remaining_fan (h : Critical P) (hf : ¬FourFamilies P) (ha : ¬Sporadic P) :
    ∃ F : PlaneMap, ∃ C : ScaledFan (P.image F), 3 ≤ C.s ∧ C.s ≤ 8 ∧
    C.T=1 ∧ ∀ i : ℤ, C.indexed.d i=1 := by
  obtain ⟨o,ho,_⟩ := h.center
  let F : PlaneMap := AffineEquiv.constVAdd ℝ ℂ (-o)
  have hz : F o = 0 := neg_add_cancel o
  have hb : Balanced (P.image F) 0 := hz ▸ ho.image F
  have hc := h.affine_critical F
  let B := hc.orderedFan hb
  let C : ScaledFan (P.image F) := ⟨B,hb,B.gaps hc hb⟩
  exact ⟨F,C,C.remaining hc (fun g => hf (FourFamilies.pull F g)) (fun g => ha (Sporadic.pull F g))⟩

theorem sporadic_from_eighteen (hn : 18 ≤ P.card) :
    (Critical P ∧ ¬FourFamilies P) ↔ Sporadic P := by
  refine ⟨?_,Sporadic.valid⟩
  rintro ⟨h,hf⟩
  by_contra ha
  obtain ⟨F,C,_,hs,_,hd⟩ := remaining_fan h hf ha
  have he := C.total
  rw [card_image_of_injective _ F.injective,C.single_weight hd] at he
  omega

theorem sporadic_of_short_singles (H : ShortSingles) :
    (Critical P ∧ ¬FourFamilies P) ↔ Sporadic P := by
  refine ⟨?_,Sporadic.valid⟩
  rintro ⟨h,hf⟩
  by_contra ha
  obtain ⟨F,C,hl,hu,ht,hd⟩ := remaining_fan h hf ha
  have hm := H C (h.affine_critical F) hl hu ht hd (fun g => hf (FourFamilies.pull F g))
  apply ha
  apply Sporadic.pull F
  apply Listed.is_sporadic
  exact hm.include_in fun _ hx => List.mem_append_left _ (List.mem_append_right _ hx)

end Directions.Critical
