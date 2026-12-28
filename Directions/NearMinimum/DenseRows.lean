module

public import Directions.NearMinimum.ExtraRowsRound

/-!
# Exact deletion counts from dense complete triangle observations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Views.Spread CompleteViews
open scoped Classical

variable {P : Finset ℂ} {I : Finset ℕ} {T : ℕ → Tri} {k d D n : ℕ}

/-- In the absence of additive slack, every full multiple of the point count in
the row requirement removes a unit of budget available to the exceptions. -/
theorem dense_triangle_inverse (hp : General P) (ht : ∀ i ∈ I, (T i).Proper P)
    (hi : Set.InjOn T ↑I) (hk : 0<k) (hd : 0<d) (hD : 0<D)
    (hr : k*P.card ≤ d*I.card)
    (hc : (observations I T (available P T)).card ≤ D*P.card)
    (hn : capLimit d k D < P.card) :
    ∃ X ⊆ P, OnConic X ∧ P.card ≤ X.card + cap d k D ∧
      ∀ Y ⊆ P, OnConic Y → cap d k D+4 < Y.card → Y ⊆ X :=
  (show Config P I T from ⟨hp,ht,hi⟩).dense hD hk hd hr hc hn

/-- Sharpness examples at every large order with row count in [kn/d,kn/d+2). -/
theorem dense_triangle_example (hk : 0<k) (hd : 0<d)
    (ht : k ≤ d*(D-(k/d+1))) (hn : ManyRim.beginAt d (depth d k) (spaces d k D) ≤ n) :
    ∃ (P X : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri), P.card = n ∧ General P ∧ X ⊆ P ∧
      (∀ x ∈ X, ‖x‖=1) ∧ X.card+2*spaces d k D=n ∧
      (innerPoints P).card=2*spaces d k D ∧
      (∀ Y ⊆ P, X.card ≤ Y.card → OnConic Y → Y=X) ∧
      (∀ i ∈ I, (T i).Proper P) ∧ Set.InjOn T ↑I ∧ k*n ≤ d*I.card ∧
      d*I.card < k*n+2*d ∧ (observations I T (available P T)).card ≤ D*n := by
  have hs : 0<spaces d k D := Nat.div_pos ht hk
  obtain ⟨P,A,I,T,_,ha,hg,hr,hl,hc⟩ := ManyRim.every hd hk hs hn
  exact ⟨P,A,I,T,ha.size,ha.gen,ha.sub,ha.circular,ha.hull,ha.inner,ha.maximal,
    hg.proper,hg.unique,hr,hl,hc⟩

theorem dense_triangle_maximum (hk : 0<k) (hd : 0<d) (ht : k ≤ d*(D-(k/d+1))) :
    ∃ N, ∀ n ≥ N, IsGreatest (feasibleExceptions n k d D)
      (2*(d*(D-(k/d+1))/k)) := by
  have hs : 0<spaces d k D := Nat.div_pos ht hk
  have hD := (ManyRim.budget hs).1
  refine ⟨max (ManyRim.beginAt d (depth d k) (spaces d k D)) (capLimit d k D+1),?_⟩
  intro n hn
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  change IsGreatest _ (2*spaces d k D)
  constructor
  · obtain ⟨P,X,I,T,hp,hg,_,_,he,_,hm,ht,hi,hr,_,hc⟩ :=
      dense_triangle_example hk hd ht h₁
    refine ⟨P,I,T,hp,⟨hg,ht,hi⟩,hr,hc,?_⟩
    intro Y hy ho
    by_cases hh : X.card ≤ Y.card
    · rw [hm Y hy hh ho,he]
    omega
  rintro e ⟨P,I,T,hp,cfg,hr,hc,hm⟩
  subst n
  obtain ⟨X,hx,he,hu,_⟩ := cfg.dense (by omega : 0<D) hk hd hr hc h₂
  have hl := hm X hx he
  rw [cap,ite_eq_right (not_lt.mpr hD.le)] at hu
  omega

/-- At density one the upper bound drops by two, for both even and odd n. -/
theorem full_rows_maximum (hD : 3 ≤ D) :
    ∃ N, ∀ n ≥ N, IsGreatest (feasibleExceptions n 1 1 D) (2*(D-2)) := by
  simpa using dense_triangle_maximum (k:=1) (d:=1) (by decide) (by decide)
    (D:=D) (by omega)

end Directions
