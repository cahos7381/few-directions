module

public import Addenda.Results.MirrorCentre

/-!
# A single dominant centre or uniformly few half-turn pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Duo Third Trim LinearBound

variable {P Q V A B : Finset ℂ} {n D h k w : ℕ} {v : ℂ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

/-- A gap for the entire distribution of pair sums when the overlap is small. -/
theorem direction_joint_half_turns (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 7*10^29*((D+1)/2)^9*n^5 ≤ V.card^7)
    (hm : (crossCodes P Q).card ≤ D*n)
    (he : ∀ U ⊆ P ∪ Q, OnConic U → U.card+2*(D-1) ≤ (P ∪ Q).card)
    (hi : (P ∩ Q).card ≤ 1) :
    (Disjoint P Q ∧ ∀ c : ℂ, (P ∩ Q.image (fun y => c+c-y)).card ≤ 2*D) ∨
    (∃ c : ℂ, P ∩ Q ⊆ {c} ∧
      n ≤ (P ∩ Q.image (fun y => c+c-y)).card+7*(D-1)+2 ∧
      2*D+2 < (P ∩ Q.image (fun y => c+c-y)).card ∧
      ∀ t : ℂ, t ≠ c → (P ∩ Q.image (fun y => t+t-y)).card ≤ 2*D+2) := by
  obtain ⟨F,A,B,h,v,a,l⟩ := Duo.normalize hd hn hp hq hm hs hv ht he
  by_cases ha : (1:ℂ)^h = (-v)^h
  · have f := l.align ha
    have ho : Odd h := by
      rcases Nat.even_or_odd h with ho|ho
      · have := (a.close f ho).2
        rw [←image_inter _ _ F.injective,card_image_of_injective _ F.injective] at this
        omega
      exact ho
    have hb := (a.odd_refined f ho).2
    rw [mirror_image] at hb
    have := a.arithmetic
    refine .inr ⟨F.symm 0,?_,hb,by omega,a.pull_away F hi⟩
    intro x hx
    have hx' := mem_image_of_mem F hx
    rw [image_inter _ _ F.injective] at hx'
    rw [mem_singleton,←mem_singleton.mp (a.odd_inter f ho hx'),F.symm_apply_apply]
  obtain ⟨hd,_,hf⟩ := a.skew_turns l ha
  refine .inl ⟨disjoint_left.mpr ?_,fun c => ?_⟩
  · exact fun _ hx hy => disjoint_left.mp hd (mem_image_of_mem F hx) (mem_image_of_mem F hy)
  rw [← turn_image F]
  exact hf _

/-- At maximum conic defect the dominant centre belongs to the union. -/
theorem direction_joint_centre (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 7*10^29*((D+1)/2)^9*n^5 ≤ V.card^7)
    (hm : (crossCodes P Q).card ≤ D*n)
    (he : ∀ U ⊆ P ∪ Q, OnConic U → U.card+(2*D-1) ≤ (P ∪ Q).card)
    (hi : (P ∩ Q).card ≤ 1) :
    ∃ c ∈ P ∪ Q, P ∩ Q ⊆ {c} ∧
      n+5 ≤ (P ∩ Q.image (fun y => c+c-y)).card + 7*(D-1) + 6/D ∧
      2*D+2 < (P ∩ Q.image (fun y => c+c-y)).card ∧
      ∀ t : ℂ, t ≠ c → (P ∩ Q.image (fun y => t+t-y)).card ≤ 2*D+2 := by
  obtain ⟨F,A,B,h,v,a,l⟩ := Duo.normalize hd hn hp hq hm hs hv ht
    (fun U hu hU => by have := he U hu hU;omega)
  obtain ⟨hz,_,f⟩ := a.full l (pull_large F a he)
  have ho : Odd h := by
    rcases Nat.even_or_odd h with ho|ho
    · have := (a.close f ho).2
      rw [←image_inter _ _ F.injective,card_image_of_injective _ F.injective] at this
      omega
    exact ho
  have hc := (a.full_budget f ho (pull_large F a he)).2
  have hb := (a.odd_refined f ho).2
  rw [mirror_image] at hb
  have := a.arithmetic
  rw [mirror_image] at hc
  rw [←image_union] at hz
  refine ⟨F.symm 0,?_,?_,hc,by omega,a.pull_away F hi⟩
  · obtain ⟨y,hy,hy'⟩ := mem_image.mp hz
    rwa [←hy',F.symm_apply_apply]
  intro x hx
  have hx' := mem_image_of_mem F hx
  rw [image_inter _ _ F.injective] at hx'
  rw [mem_singleton,←mem_singleton.mp (a.odd_inter f ho hx'),F.symm_apply_apply]

/-- The order, the unused positions and the number of unmatched points
are charged together. The correction depends on the number of paired poles. -/
theorem direction_joint_odd_budget (a : Near P Q A B n D C₀) (l : Layers A B h 1 v)
    (hh : Odd h) :
    let k := D-1
    let s := (A ∪ negs B).card
    let d := (doublets P Q A B).card
    k ≤ d+1 ∧ d ≤ k ∧ s ≤ h ∧
    h-s+(d+1)*unmatched P Q+(D*n-(crossCodes P Q).card) ≤ 7*k^2+D+d :=
  a.charged (l.align (a.odd_phase l hh)) hh

theorem direction_joint_odd_range (a : Near P Q A B n D C₀) (l : Layers A B h 1 v) (hh : Odd h)
    (he : (A ∪ B).card+(2*D-1) ≤ (P ∪ Q).card) :
    let k := D-1
    let s := (A ∪ negs B).card
    s+D = n+unmatched P Q ∧ h+s*k ≤ (crossCodes P Q).card+6*k^2 ∧
      (crossCodes P Q).card ≤ h+s*k+k*D/2 :=
  a.sandwich (l.align (a.odd_phase l hh)) hh he

theorem direction_joint_centre_examples (hw : w < k) (ho : Odd (n+k*(k-w)))
    (hn : k*(k-w)+2*k+7 ≤ n) :
    ∃ P Q S, Duo.Example P Q S n (2*k+1) ((k+1)*n) ∧
      rimOrder P Q = n+k*(k-w) ∧ n = (P ∩ negs Q).card + (w+1) ∧
      ∀ c : ℂ, (P ∩ Q.image (fun y => c+c-y)).card + (w+1) ≤ n ∧
        ((P ∩ Q.image (fun y => c+c-y)).card + (w+1) = n ↔ c = 0) := by
  obtain ⟨P,Q,S,e,he,hm⟩ := trade hw ho hn
  have := unmatched_eq P Q
  have := e.size₂
  have hf : n = (P ∩ negs Q).card + (w+1) := by omega
  exact ⟨P,Q,S,e,he,hf,e.best hw hn hf⟩

end Directions
