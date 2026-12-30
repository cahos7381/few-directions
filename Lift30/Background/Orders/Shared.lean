module

public import Lift30.Background.Orders.SharedOdd

/-!
# Stability and a gap theorem for the intersection using only cross directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Duo Third Trim LinearBound

variable {P Q V A B : Finset ℂ} {n D h k w : ℕ} {v : ℂ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

/-- The sides of the principal ellipse have the same polygon order. Three
possibilities remain, each realized for arbitrarily large sets. -/
theorem direction_joint_stability (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 7*10^29*((D+1)/2)^9*n^5 ≤ V.card^7)
    (hm : (crossCodes P Q).card ≤ D*n)
    (he : ∀ U ⊆ P ∪ Q, OnConic U → U.card+2*(D-1) ≤ (P ∪ Q).card) :
    ∃ (F : ℂ ≃ᵃ[ℝ] ℂ) (A B : Finset ℂ) (h : ℕ) (v : ℂ),
      let X := P.image F
      let Y := Q.image F
      let k := D-1
      let m := (crossCodes P Q).card
      Near X Y A B n D C₀ ∧ Layers A B h 1 v ∧
      X.filter C₀ = A ∧ Y.filter C₀ = B ∧
      A ⊆ roots h ∧ B ⊆ layer h v ∧ (crossCodes A B).card = h ∧
      n ≤ h+2*k+1 ∧ h+(D*n-m) ≤ n+30*k^2+9*k ∧
      ((Even h ∧ B ⊆ roots h ∧ 2 ≤ (X ∩ Y).card ∧
        n+(D*n-m)+5*k ≤ (X ∩ Y).card+30*k^2+2) ∨
       (Odd h ∧ negs B ⊆ roots h ∧ X ∩ Y ⊆ {0} ∧
        n+7 ≤ (X ∩ negs Y).card+29*k ∧
        k*unmatched X Y+8*k+(D*n-m) ≤ 29*k^2+1) ∨
       (Even h ∧ v^h ≠ 1 ∧ 0 ∉ X ∪ Y ∧ Disjoint X Y ∧
        (A ∪ B).card+2*k = (X ∪ Y).card ∧
        SymmetricAtZero (X \ A) ∧ SymmetricAtZero (Y \ B))) := by
  obtain ⟨F,A,B,h,v,a,l⟩ := Duo.normalize hd hn hp hq hm hs hv ht he
  have hl := (a.limits l).1
  have hc := a.trichotomy l
  rw [affine_cross] at hl hc
  have := a.sizes
  have := l.short
  exact ⟨F,A,B,h,v,a,l,a.rim,a.swap.rim,l.roots,l.right,l.length,by omega,hl,hc⟩

/-- Either the two colours meet in at most one point or they agree except
for quadratically many points. No coordinate change is needed here. -/
theorem direction_joint_gap (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 7*10^29*((D+1)/2)^9*n^5 ≤ V.card^7)
    (hm : {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ Q, x ≠ y ∧
      L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard ≤ D*n)
    (he : ∀ U ⊆ P ∪ Q, OnConic U → U.card+2*(D-1) ≤ (P ∪ Q).card) :
    (P ∩ Q).card ≤ 1 ∨ n ≤ (P ∩ Q).card+30*(D-1)^2 := by
  change {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ Q, x ≠ y ∧ L = ray (x-y)}.ncard ≤ _ at hm
  rw [card_cross] at hm
  obtain ⟨F,A,B,h,v,a,l⟩ := Duo.normalize hd hn hp hq hm hs hv ht he
  have ht := a.gap l
  rw [←image_inter _ _ F.injective,card_image_of_injective _ F.injective] at ht
  omega

/-- At the maximum, a small intersection forces a genuine half-turn about
a point of the union, pairing all but linearly many points in each colour. -/
theorem direction_joint_mirror (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 7*10^29*((D+1)/2)^9*n^5 ≤ V.card^7)
    (hm : (crossCodes P Q).card ≤ D*n)
    (he : ∀ U ⊆ P ∪ Q, OnConic U → U.card+(2*D-1) ≤ (P ∪ Q).card)
    (hi : (P ∩ Q).card ≤ 1) :
    ∃ c ∈ P ∪ Q, P ∩ Q ⊆ {c} ∧
      n+7 ≤ (P ∩ Q.image (fun y => c+c-y)).card + 29*(D-1) := by
  obtain ⟨F,A,B,h,v,a,l⟩ := Duo.normalize hd hn hp hq hm hs hv ht
    (fun U hu hU => by have := he U hu hU;omega)
  obtain ⟨hz,_,f⟩ := a.full l (pull_large F a he)
  have ho : Odd h := by
    rcases Nat.even_or_odd h with ho|ho
    · have := (a.close f ho).2
      rw [←image_inter _ _ F.injective,card_image_of_injective _ F.injective] at this
      omega
    exact ho
  have hc := (a.matching f ho).2
  rw [mirror_image] at hc
  rw [←image_union] at hz
  refine ⟨F.symm 0,?_,?_,hc⟩
  · obtain ⟨y,hy,hy'⟩ := mem_image.mp hz
    rwa [←hy',F.symm_apply_apply]
  intro x hx
  have hx' := mem_image_of_mem F hx
  rw [image_inter _ _ F.injective] at hx'
  rw [mem_singleton,←mem_singleton.mp (a.odd_inter f ho hx'),F.symm_apply_apply]

/-- An estimate from all effective endpoints, valid also for unmatched phases. -/
theorem direction_joint_estimate (a : Near P Q A B n D C₀) (l : Layers A B h 1 v) :
    ∃ I, Poles (P ∪ Q) (A ∪ B) I D ∧
      let k := D-1
      let L := h + ∑ p ∈ I, (Duo.domain P Q A B p).card
      L ≤ (crossCodes P Q).card + 28*k^2+8*k ∧
      (crossCodes P Q).card ≤ L+k^2 ∧
      ((1:ℂ)^h = (-v)^h → L+10*k ≤ (crossCodes P Q).card + 28*k^2) := by
  obtain ⟨I,i⟩ := a.poles
  refine ⟨I,i,?_,a.upper l i,fun he => a.lower (l.align he) i⟩
  rw [add_right_comm]
  exact a.tariff l i


/-- In the odd case the linear number of unmatched sites enters the
direction count with coefficient D-1. -/
theorem direction_joint_odd (a : Near P Q A B n D C₀) (l : Layers A B h 1 v) (hh : Odd h)
    (he : (A ∪ B).card+(2*D-1) ≤ (P ∪ Q).card) :
    let k := D-1
    let s := (A ∪ negs B).card
    s+D = n+unmatched P Q ∧ h+s*k+10*k ≤ (crossCodes P Q).card+28*k^2 ∧
      (crossCodes P Q).card ≤ h+s*k+k*D/2 :=
  a.odd_sandwich (l.align (a.odd_phase l hh)) hh he

theorem direction_joint_odd_examples (hw : w < k) (ho : Odd (n+k*(k-w)))
    (hn : k*(k-w)+2*k+7 ≤ n) :
    ∃ P Q S, Duo.Example P Q S n (2*k+1) ((k+1)*n) ∧
      rimOrder P Q = n+k*(k-w) ∧ n = (P ∩ negs Q).card + (w+1) := by
  obtain ⟨P,Q,S,e,he,hm⟩ := trade hw ho hn
  have := unmatched_eq P Q
  have := e.size₂
  exact ⟨P,Q,S,e,he,by omega⟩

theorem direction_joint_even_examples (hn : Even n) (hk : Even k) (hc : k^2+2*k+7 ≤ n) :
    ∃ P Q, EvenExample P Q (roots (n+k^2)) n k (n+k^2) ∧
      (P ∩ Q).card + k^2+2*k = n ∧
      crossCodes (insert 0 P) (insert 0 Q) = crossCodes P Q ∧
      ∀ U ⊆ insert 0 (P ∪ Q), OnConic U → U.card+2*k+1 ≤ (insert 0 (P ∪ Q)).card :=
  hinge_centre hn hk hc

theorem direction_joint_skew_examples (hn : Even n) (hk : Even k) (hc : k^2+2*k+7 ≤ n)
    (hv : ‖v‖ = 1) (ho : v^(n+k^2) ≠ 1) :
    ∃ P Q S, EvenExample P Q S n k (n+k^2) ∧ Disjoint P Q ∧
      P.filter C₀ ⊆ roots (n+k^2) ∧ Q.filter C₀ ⊆ layer (n+k^2) v :=
  skew hn hk hc hv ho

end Directions
