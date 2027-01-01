/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemLower
public import Odd31.Segments.SystemMain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The exact optimal size of a partial system in every odd critical configuration. -/

namespace System

open Atlas

variable {P Q : Finset ℂ} {m : ℕ}

theorem info13 : Critical (atIndex 13) ∧ (atIndex 13).card = 15 ∧
    ¬ HasCompleteSystem (atIndex 13) := by
  have hm : atIndex 13 ∈ systemObstructions :=
    List.mem_map.mpr ⟨13,by decide,rfl⟩
  obtain ⟨hc,_,_,hn⟩ := obstruction_valid hm
  refine ⟨hc,?_,hn⟩
  rw [index_card (i:=13) (by rw [specs_length];decide)]
  rfl

theorem optimum13 : Optimal (atIndex 13) 13 := by
  have hh : 13 = (lines (atIndex 13)).card-1 := by
    rw [info13.1.exact_count,info13.2.1]
  conv_rhs => rw [hh]
  apply optimal_one_short info13.2.2
  rw [←hh]
  exact Lower.size13

theorem info23 : Critical (atIndex 23) ∧ (atIndex 23).card = 17 ∧
    ¬ HasCompleteSystem (atIndex 23) := by
  have hm : atIndex 23 ∈ systemObstructions :=
    List.mem_map.mpr ⟨23,by decide,rfl⟩
  obtain ⟨hc,_,_,hn⟩ := obstruction_valid hm
  refine ⟨hc,?_,hn⟩
  rw [index_card (i:=23) (by rw [specs_length];decide)]
  rfl

theorem optimum23 : Optimal (atIndex 23) 14 := by
  refine ⟨Lower.size23,fun m hm => ?_⟩
  have hu : m+2 ≤ (lines (atIndex 23)).card := Double.upper hm
  rw [info23.1.exact_count,info23.2.1] at hu
  omega

theorem info41 : Critical (atIndex 41) ∧ (atIndex 41).card = 23 ∧
    ¬ HasCompleteSystem (atIndex 41) := by
  have hm : atIndex 41 ∈ systemObstructions :=
    List.mem_map.mpr ⟨41,by decide,rfl⟩
  obtain ⟨hc,_,_,hn⟩ := obstruction_valid hm
  refine ⟨hc,?_,hn⟩
  rw [index_card (i:=41) (by rw [specs_length];decide)]
  rfl

theorem optimum41 : Optimal (atIndex 41) 21 := by
  have hh : 21 = (lines (atIndex 41)).card-1 := by
    rw [info41.1.exact_count,info41.2.1]
  rw [hh]
  apply optimal_one_short info41.2.2
  rw [←hh]
  exact Lower.size41

theorem info89 : Critical (atIndex 89) ∧ (atIndex 89).card = 17 ∧
    ¬ HasCompleteSystem (atIndex 89) := by
  have hm : atIndex 89 ∈ systemObstructions :=
    List.mem_map.mpr ⟨89,by decide,rfl⟩
  obtain ⟨hc,_,_,hn⟩ := obstruction_valid hm
  refine ⟨hc,?_,hn⟩
  rw [index_card (i:=89) (by rw [specs_length];decide)]
  rfl

theorem optimum89 : Optimal (atIndex 89) 15 := by
  have hh : 15 = (lines (atIndex 89)).card-1 := by
    rw [info89.1.exact_count,info89.2.1]
  rw [hh]
  apply optimal_one_short info89.2.2
  rw [←hh]
  exact Lower.size89

/-- The three classes missing one direction. -/
def OneMiss (P : Finset ℂ) : Prop :=
  ∃ Q ∈ [atIndex 13,atIndex 41,atIndex 89], affineClass P = affineClass Q

/-- The single class missing two directions. -/
def TwoMiss (P : Finset ℂ) : Prop := affineClass P = affineClass (atIndex 23)

theorem Optimal.transfer (h : Optimal Q m) (he : affineClass P = affineClass Q) :
    Optimal P m := by
  obtain ⟨F,rfl⟩ := affineClass_eq.mp he
  exact (optimal_image_iff F).mp h

theorem OneMiss.info (h : OneMiss P) :
    SystemObstruction P ∧ (P.card = 15 ∨ P.card = 17 ∨ P.card = 23) ∧ Optimal P (P.card-2) := by
  obtain ⟨Q,hQ,he⟩ := h
  obtain ⟨F,hF⟩ := affineClass_eq.mp he
  have hm : Q ∈ systemObstructions := by
    change Q ∈ [atIndex 13,atIndex 23,atIndex 41,atIndex 89]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hQ ⊢
    tauto
  have ho : SystemObstruction P := ⟨_,hm,F,hF⟩
  refine ⟨ho,obstruction_card ho,?_⟩
  rw [←card_image_of_injective P F.injective,hF]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl|rfl
  · rw [info13.2.1]
    exact optimum13.transfer he
  · rw [info41.2.1]
    exact optimum41.transfer he
  rw [info89.2.1]
  exact optimum89.transfer he

theorem TwoMiss.info (h : TwoMiss P) :
    SystemObstruction P ∧ P.card = 17 ∧ Optimal P 14 := by
  obtain ⟨F,hF⟩ := affineClass_eq.mp h
  have hm : atIndex 23 ∈ systemObstructions := List.mem_map.mpr ⟨23,by decide,rfl⟩
  refine ⟨⟨_,hm,F,hF⟩,?_,optimum23.transfer h⟩
  rw [←card_image_of_injective P F.injective,hF,info23.2.1]

theorem obstruction_iff : SystemObstruction P ↔ OneMiss P ∨ TwoMiss P := by
  refine ⟨?_,fun h => h.elim (fun h => h.info.1) (fun h => h.info.1)⟩
  rintro ⟨Q,hQ,hf⟩
  change Q ∈ [atIndex 13,atIndex 23,atIndex 41,atIndex 89] at hQ
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl|rfl|rfl
  · exact Or.inl ⟨_,List.mem_cons_self,affineClass_eq.mpr hf⟩
  · exact Or.inr (affineClass_eq.mpr hf)
  · exact Or.inl ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,affineClass_eq.mpr hf⟩
  exact Or.inl ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    affineClass_eq.mpr hf⟩

theorem trichotomy (h : Critical P) :
    (HasCompleteSystem P ∧ Optimal P (P.card-1)) ∨
    (OneMiss P ∧ Optimal P (P.card-2)) ∨ (TwoMiss P ∧ Optimal P (P.card-3)) := by
  by_cases hs : HasCompleteSystem P
  · exact Or.inl ⟨hs,by rw [←h.exact_count];exact optimal_full hs⟩
  rcases obstruction_iff.mp (critical_system_iff.mp ⟨h,hs⟩) with h₁|h₂
  · exact Or.inr (Or.inl ⟨h₁,h₁.info.2.2⟩)
  exact Or.inr (Or.inr ⟨h₂,by rw [h₂.info.2.1];exact h₂.info.2.2⟩)

/-- Every odd critical point set of size $n$ admits $n-3$ pairwise
non-avoiding primitive segments with distinct directions. -/
theorem universal_bound (h : Critical P) : HasSize P (P.card-3) := by
  rcases trichotomy h with ⟨_,h₁⟩|⟨_,h₂⟩|⟨_,h₃⟩
  · exact h₁.1.mono (by omega)
  · exact h₂.1.mono (by omega)
  exact h₃.1

theorem penultimate_iff (h : Critical P) : HasSize P (P.card-2) ↔ ¬TwoMiss P := by
  constructor
  · intro hh he
    have := he.info.2.2.2 _ hh
    rw [he.info.2.1] at this
    omega
  intro hn
  rcases trichotomy h with ⟨_,h₁⟩|⟨_,h₂⟩|⟨he,_⟩
  · exact h₁.1.mono (by omega)
  · exact h₂.1
  exact (hn he).elim

end System


end Directions.Critical
