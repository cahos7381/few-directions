/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexAxes
public import Critical31.Singleton.SingleEnd
public import Critical31.Fan.CriticalFanBuild
public import Critical31.Fan.CriticalFanGaps

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

variable {P : Finset ℂ}

theorem FourFamilies.pull (F : PlaneMap) (h : FourFamilies (P.image F)) :
    FourFamilies P := by
  rcases h with (⟨G,A,ha,hA,he⟩|⟨G,q,m,n,hq,hm,hn,he⟩|⟨G,r,m,n,hr,he⟩)|
    ⟨hm,hn,G,he⟩
  · exact Or.inl (Or.inl ⟨F.trans G,A,ha,hA,by rw [image_image] at he;exact he⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨F.trans G,q,m,n,hq,hm,hn,by rw [image_image] at he;exact he⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨F.trans G,r,m,n,hr,by rw [image_image] at he;exact he⟩))
  rw [card_image_of_injective _ F.injective] at hm hn he
  exact Or.inr ⟨hm,hn,F.trans G,by rw [image_image] at he;exact he⟩

theorem ScaledFan.four_families (C : ScaledFan P) (S : MixedSymbolic) (G : MixedGraph)
    (h : Critical P) (hw : 50 ≤ P.card) : FourFamilies P := by
  have h₁ := C.total
  have hn : 25 ≤ C.indexed.weight := by omega
  have h₂ := C.two
  rcases h₂.eq_or_lt with hs|hs
  · exact Or.inl ((C.two_models hs.symm).imp_right Or.inl)
  by_cases hd : ∃ i : ℤ, 1 < C.indexed.d i
  · exact Or.inl (Or.inr (Or.inr (C.repeated_tricolumnar S G h hs hn hd)))
  push Not at hd
  have hu (i : ℤ) : C.indexed.d i = 1 :=
    le_antisymm (hd i) (C.indexed.d_pos i)
  rw [C.single_weight hu] at hn
  exact (C.singleton_models h (by omega) hu).imp_left (fun ht => Or.inr (Or.inr ht))

/-- Classification forward implication for odd critical sets.
The first two inputs are finite, independently checkable certificates. -/
theorem critical_four_families (S : MixedSymbolic) (G : MixedGraph)
    (h : Critical P) (hw : 50 ≤ P.card) : FourFamilies P := by
  obtain ⟨o,ho,_⟩ := h.center
  let F : PlaneMap := AffineEquiv.constVAdd ℝ ℂ (-o)
  have hz : F o = 0 := neg_add_cancel o
  have hb : Balanced (P.image F) 0 := hz ▸ ho.image F
  have hc := h.affine_critical F
  let B := hc.orderedFan hb
  let C : ScaledFan (P.image F) := ⟨B,hb,B.gaps hc hb⟩
  exact FourFamilies.pull F (C.four_families S G hc
    (by rwa [card_image_of_injective _ F.injective]))

theorem critical_iff_four_families (S : MixedSymbolic) (G : MixedGraph)
    (hw : 50 ≤ P.card) : Critical P ↔ FourFamilies P :=
  ⟨fun h => critical_four_families S G h hw,FourFamilies.critical⟩

end Directions.Critical
