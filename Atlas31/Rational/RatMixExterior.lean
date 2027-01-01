/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Rational.RatMixRoot

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open IndexedSpokes.RatWindow

namespace MixCert.Catalog

/-! Two exterior points on distinct rays leave just one gap between them.
Test the two shortest potentially missing differences after four or five
initial radii. Horizontal exterior rows have already been separated out. -/

variable {m : List ℕ} {w : Atlas.Chart} {f : ℕ → ℕ → V} {b : ℕ} {p : V}

theorem pair_active (H : Atlas.Complete m w) (h₁ : n m 1=1) :
    Active [n m 0,1,1] m := by
  have hs := H.many
  refine ⟨⟨by simp,hs,?_,?_,?_⟩,rfl⟩
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact H.full.pos 0 (by omega)
    · exact Nat.one_pos
    exact Nat.one_pos
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact le_rfl
    · exact h₁.ge
    exact H.full.pos _ hs
  intro i hi hh
  simp only [List.length_cons,List.length_nil] at hh
  rw [show i=1 by omega]
  exact h₁.symm

theorem four_initial (H : Atlas.Complete m w) (h₀ : 4 ≤ n m 0) (h₁ : n m 1=1) :
    MixedFacts [4,1,1] w false := by
  have hs := H.many
  apply H.full.sub
  refine ⟨by decide,hs,?_,?_,?_⟩
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> decide
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact h₀
    · exact h₁.ge
    exact H.full.pos _ hs
  intro i hi hh
  simp only [List.length_cons,List.length_nil] at hh
  rw [show i=1 by omega]
  exact h₁.symm

theorem fifth_complete (H : MixedFacts [5,1,1] w false) (hz : (f 2 0).At (w 2 0))
    (hb : 2 ≤ b) (hb' : b < 5) (hf : ∀ a, a < b → (f 0 a).At (w 0 a)) :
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

theorem fifth_fit (F : Fits [4,1,1] w f) (hp : p.At (w 0 4)) :
    Fits [5,1,1] w (push f 0 4 p) := by
  intro i a hi ha
  have hh : i<3 := hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · have hl : a<5 := ha
    rcases lt_or_eq_of_le (show a≤4 by omega) with h|rfl
    · simp only [push,h.ne,and_false,ite_false]
      exact F 0 a (by decide) h
    exact hp
  · exact F 1 a (by decide) ha
  exact F 2 a (by decide) ha

def excluded (d : ℕ) (f : ℕ → ℕ → V) : Bool :=
  [Test.off,.diff 0 1 1 0,.diff 0 2 1 0].any (pass [] [d,1,1] f)

theorem excluded_sound {d : ℕ} (H : Atlas.Complete [d,1,1] w) (F : Fits [d,1,1] w f)
    (h : excluded d f = true) : False := by
  obtain ⟨t,_,hp⟩ := List.any_eq_true.mp h
  obtain ⟨_,hn,_⟩ := pass_sound H F hp
  exact List.not_mem_nil hn

def exterior (f : ℕ → ℕ → V) : Bool :=
  (pairs f).all fun e =>
    let g := fill f e
    excluded 4 g && (radii g 4).all (fun p => excluded 5 (push g 0 4 p))

theorem exterior_sound (H : Atlas.Complete m w) (hl : 4 ≤ n m 0) (hr : n m 0 ≤ 5)
    (h₁ : n m 1=1) (hw : m.sum = n m 0+2) (F : Fits [2,1,1] w f)
    (he : exterior f = true) : False := by
  obtain ⟨e,he',hp,hq⟩ := pairs_complete (four_initial H hl h₁) F
  have hg := filled (e:=e) F hp hq
  simp only [exterior,List.all_eq_true,Bool.and_eq_true] at he
  obtain ⟨h₄,h₅⟩ := he e he'
  have hm := (pair_active H h₁).finish H.window (by simp [hw])
  rcases (show n m 0 = 4 ∨ n m 0 = 5 by omega) with h|h
  · rw [h] at hm
    subst m
    exact excluded_sound H hg h₄
  rw [h] at hm
  subst m
  obtain ⟨q,hq,hy⟩ := fifth_complete H.window.toMixedFacts (hg 2 0 (by decide) (by decide))
    (b:=4) (by decide) (by decide) (fun a h => hg 0 a (by decide) h)
  exact excluded_sound H (fifth_fit hg hy) (h₅ q hq)

end MixCert.Catalog

end Directions.Critical
