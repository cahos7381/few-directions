module

public import Directions.NearMinimum.CompleteObsAll

/-!
# Exact maximum number of exceptions from a linear budget of observed triples
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Views.Spread CompleteViews
open scoped Classical

variable {P : Finset ℂ} {I : Finset ℕ} {T : ℕ → Tri} {k d D n s : ℕ}

/-- All observations of a given row come from all points except its three vertices.
No hypothesis on line stabbing, vertex sharing, or the number of single directions. -/
theorem complete_triangle_inverse (hp : General P) (ht : ∀ i ∈ I, (T i).Proper P)
    (hi : Set.InjOn T ↑I) (hk : 0<k) (hd : 0<d) (hD : 0<D)
    (hr : k*P.card ≤ d*I.card+s)
    (hc : (observations I T (available P T)).card ≤ D*P.card)
    (hn : CompleteViews.threshold d D s < P.card) :
    ∃ X ⊆ P, OnConic X ∧ P.card ≤ X.card + max 1 (2*(d*(D-1)/k)) ∧
      ∀ Y ⊆ P, OnConic Y → max 1 (2*(d*(D-1)/k))+4 < Y.card → Y ⊆ X :=
  (show Config P I T from ⟨hp,ht,hi⟩).inverse hD hk hd hr hc hn

/-- At every sufficiently large order, with the exact count of observed triples.
The exceptional points can all be chosen in the interior. -/
theorem complete_triangle_example (hk : 0<k) (hd : k<d) (hD : 2≤D)
    (hn : RimRows.first d k D ≤ n) :
    ∃ (P X : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri), P.card = n ∧ General P ∧ X ⊆ P ∧ (∀ x ∈ X, ‖x‖ = 1) ∧
      X.card+2*(d*(D-1)/k)=n ∧ (innerPoints P).card=2*(d*(D-1)/k) ∧
      (∀ Y ⊆ P, X.card ≤ Y.card → OnConic Y → Y=X) ∧
      (∀ i ∈ I, (T i).Proper P) ∧ Set.InjOn T ↑I ∧ k*n ≤ d*I.card ∧
      (observations I T (available P T)).card ≤ D*n ∧
      (observations I T (available P T)).card =
        n+n%2-2*(d*(D-1)/k)+(d*(D-1)/k)*I.card := by
  obtain ⟨P,A,I,T,_,ha,hg,hr,hc,he⟩ := RimRows.every hk hd hD hn
  rw [ha.size] at hr hc
  exact ⟨P,A,I,T,ha.size,ha.gen,ha.sub,ha.circular,ha.hull,ha.inner,ha.maximal,
    hg.proper,hg.unique,hr,hc,he⟩

/-- An exception count e is feasible if no conic covers more than n-e points. -/
def feasibleExceptions (n k d D : ℕ) : Set ℕ :=
  {e | ∃ P I T, P.card=n ∧ Config P I T ∧ k*n ≤ d*I.card ∧
    (observations I T (available P T)).card ≤ D*n ∧
    ∀ X ⊆ P, OnConic X → X.card+e ≤ n}

/-- Exact extremal theorem for every fixed rational density strictly between
zero and one, every integer budget multiplier at least two and both parities. -/
theorem complete_triangle_maximum (hk : 0<k) (hd : k<d) (hD : 2≤D) :
    ∃ N, ∀ n ≥ N, IsGreatest (feasibleExceptions n k d D) (2*(d*(D-1)/k)) := by
  refine ⟨max (RimRows.first d k D) (CompleteViews.threshold d D 0+1),?_⟩
  intro n hn
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  constructor
  · obtain ⟨P,X,I,T,hp,hg,_,_,he,_,hm,ht,hi,hr,hc,_⟩ :=
      complete_triangle_example hk hd hD h₁
    refine ⟨P,I,T,hp,⟨hg,ht,hi⟩,hr,hc,?_⟩
    intro Y hy ho
    by_cases hh : X.card ≤ Y.card
    · rw [hm Y hy hh ho,he]
    omega
  rintro e ⟨P,I,T,hp,cfg,hr,hc,hm⟩
  subst n
  obtain ⟨X,hx,he,hu,_⟩ := complete_triangle_inverse cfg.gen cfg.proper cfg.unique hk
    (by omega : 0<d) (by omega : 0<D) (show k*P.card ≤ d*I.card+0 by omega) hc h₂
  have hl := hm X hx he
  have hv : 0<d*(D-1)/k := Nat.div_pos (hd.le.trans
    (Nat.le_mul_of_pos_right _ (by omega : 0<D-1))) hk
  omega

end Directions
