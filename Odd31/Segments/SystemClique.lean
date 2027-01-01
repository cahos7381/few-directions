/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemPartial

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A kernel checker for clique upper bounds by branching and coloring. -/

namespace System

namespace Clique

variable {α : Type} [DecidableEq α] {A : Finset α} {V : List α} {k : ℕ}

def IsClique (adj : α → α → Bool) (A : Finset α) : Prop :=
  (A : Set α).Pairwise (fun e f => adj e f = true)

def Covers (A : Finset α) (V : List α) := ∀ e ∈ A, e ∈ V

def stable (adj : α → α → Bool) : List α → Bool
  | [] => true
  | e::V => V.all (fun f => !adj e f) && stable adj V

variable {adj : α → α → Bool}

theorem stable_small (h : IsClique adj A) (hv : Covers A V) (hs : stable adj V = true) :
    A.card ≤ 1 := by
  rw [card_le_one]
  intro e he f hf
  have he' := hv e he
  have hf' := hv f hf
  by_contra hn
  clear hv
  induction V with
  | nil => simp at he'
  | cons w V ih =>
    rw [stable,Bool.and_eq_true] at hs
    rcases List.mem_cons.mp he' with rfl|heu
    · rcases List.mem_cons.mp hf' with rfl|hfu
      · contradiction
      simpa [h he hf hn] using List.all_eq_true.mp hs.1 _ hfu
    rcases List.mem_cons.mp hf' with rfl|hfu
    · simpa [h hf he (Ne.symm hn)] using List.all_eq_true.mp hs.1 _ heu
    exact ih hs.2 heu hfu

theorem coloring {C : List (List α)} (h : IsClique adj A) (hv : Covers A C.flatten)
    (hs : C.all (stable adj) = true) : A.card ≤ C.length := by
  induction C generalizing A with
  | nil =>
    have he : A = ∅ := eq_empty_iff_forall_notMem.mpr fun e he => List.not_mem_nil (hv _ he)
    rw [he,card_empty,List.length_nil]
  | cons T C ih =>
    rw [List.all_cons,Bool.and_eq_true] at hs
    let p := fun e => e ∈ T
    have h₁ : (A.filter p).card ≤ 1 := by
      apply stable_small (adj:=adj) _ _ hs.1
      · exact fun _ he _ hf => h (mem_filter.mp he).1 (mem_filter.mp hf).1
      exact fun _ he => (mem_filter.mp he).2
    have h₂ : (A.filter (fun e => ¬p e)).card ≤ C.length := by
      apply ih _ _ hs.2
      · exact fun _ he _ hf => h (mem_filter.mp he).1 (mem_filter.mp hf).1
      intro e he
      obtain ⟨ha,ht⟩ := mem_filter.mp he
      have hh := hv _ ha
      rw [List.flatten_cons,List.mem_append] at hh
      exact hh.resolve_left ht
    have := card_filter_add_card_filter_not (s:=A) p
    rw [List.length_cons]
    omega

/-- A branch proves the upper bound first on cliques containing the chosen
vertex, then on those excluding it. A terminal node supplies a coloring. -/
inductive Plan
  | stop (groups : List (List ℕ))
  | branch (v : ℕ) (used skipped : Plan)

def verify (get : ℕ → α) (adj : α → α → Bool) : Plan → ℕ → List α → Bool
  | .stop groups, k, V =>
    let C := groups.map (List.map get)
    decide (C.length ≤ k) && C.all (stable adj) && V.all (C.flatten.contains ·)
  | .branch v yes no, k, V =>
    0 < k && verify get adj yes (k-1) (V.filter (adj (get v))) &&
      verify get adj no k (V.filter (· != get v))

theorem sound {get : ℕ → α} {p : Plan} (h : IsClique adj A) (hv : Covers A V)
    (hc : verify get adj p k V = true) : A.card ≤ k := by
  induction p generalizing k V A with
  | stop groups =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hc
    refine (coloring h ?_ hc.1.2).trans hc.1.1
    exact fun e he => List.contains_iff_mem.mp (List.all_eq_true.mp hc.2 _ (hv _ he))
  | branch v yes no ih jh =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases hm : get v ∈ A
    · have he : (A.erase (get v)).card ≤ k-1 := by
        apply ih _ _ hc.1.2
        · exact fun _ hx _ hy => h (mem_erase.mp hx).2 (mem_erase.mp hy).2
        intro e he
        obtain ⟨hn,ho⟩ := mem_erase.mp he
        exact List.mem_filter.mpr ⟨hv _ ho,h hm ho hn.symm⟩
      rw [card_erase_of_mem hm] at he
      omega
    apply jh h _ hc.2
    intro e he
    exact List.mem_filter.mpr ⟨hv _ he,by simp [show e ≠ get v by rintro rfl; contradiction]⟩

end Clique

end System


end Directions.Critical
