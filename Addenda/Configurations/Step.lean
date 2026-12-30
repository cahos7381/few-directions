module

public import Addenda.Configurations.StepBuild

/-!
# The sharp bound at a second half-turn centre
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Duo Third Trim LinearBound

variable {P Q V A B : Finset ℂ} {n D h k w : ℕ} {v : ℂ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

/-- The existence of even one centre pairing more than 2D points
bounds the multiplicity of every other midpoint by D. -/
theorem direction_joint_second (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 7*10^29*((D+1)/2)^9*n^5 ≤ V.card^7)
    (hm : (crossCodes P Q).card ≤ D*n)
    (he : ∀ U ⊆ P ∪ Q, OnConic U → U.card+2*(D-1) ≤ (P ∪ Q).card)
    (hi : (P ∩ Q).card ≤ 1) {c : ℂ}
    (hc : 2*D < (P ∩ Q.image (fun y => c+c-y)).card) :
    ∀ t : ℂ, t ≠ c → (P ∩ Q.image (fun y => t+t-y)).card ≤ D := by
  obtain ⟨F,A,B,h,v,a,l⟩ := Duo.normalize hd hn hp hq hm hs hv ht he
  by_cases ha : (1:ℂ)^h = (-v)^h
  · have f := l.align ha
    have ho : Odd h := by
      rcases Nat.even_or_odd h with ho|ho
      · have := (a.close f ho).2
        rw [←image_inter _ _ F.injective,card_image_of_injective _ F.injective] at this
        omega
      exact ho
    have h₁ := a.other_pull F f ho
    have he : c = F.symm 0 := by
      by_contra e
      have := h₁ c e
      omega
    rwa [he]
  have := (a.skew_turns l ha).2.2 (F c)
  rw [turn_image] at this
  omega

/-- At full defect the number D is the exact uniform bound away
from the centre. Both statements are in the original coordinates. -/
theorem direction_joint_peak (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ)
    (ht : 7*10^29*((D+1)/2)^9*n^5 ≤ V.card^7)
    (hm : (crossCodes P Q).card ≤ D*n)
    (he : ∀ U ⊆ P ∪ Q, OnConic U → U.card+(2*D-1) ≤ (P ∪ Q).card)
    (hi : (P ∩ Q).card ≤ 1) :
    ∃ c ∈ P ∪ Q, P ∩ Q ⊆ {c} ∧
      n+5 ≤ (P ∩ Q.image (fun y => c+c-y)).card + 7*(D-1) + 6/D ∧
      2*D+2 < (P ∩ Q.image (fun y => c+c-y)).card ∧
      ∀ t : ℂ, t ≠ c → (P ∩ Q.image (fun y => t+t-y)).card ≤ D := by
  obtain ⟨c,hc,h₁,h₂,h₃,_⟩ := direction_joint_centre hd hn hp hq hs hv ht hm he hi
  exact ⟨c,hc,h₁,h₂,h₃,direction_joint_second hd hn hp hq hs hv ht hm
    (fun U hu hU => by have := he U hu hU;omega) hi (by omega)⟩

/-- Explicit examples without the large inverse theorem threshold.
For odd n the direction count is exactly Dn. For even n it is Dn-1. -/
theorem direction_joint_second_family (hk : 1 ≤ k) (hn : k^2+3*k+6 ≤ n) :
    ∃ (P Q V : Finset ℂ), P.card = n ∧ Q.card = n ∧ Disjoint P Q ∧
      V ⊆ P ∧ V.card = n-k ∧
      (∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ) ∧
      (crossCodes P Q).card + (if Even n then 1 else 0) = (k+1)*n ∧
      (∃ S ⊆ P ∪ Q, OnConic S ∧ S.card+(2*k+1) = (P ∪ Q).card ∧
        ∀ U ⊆ P ∪ Q, OnConic U → U.card ≤ S.card) ∧
      (P ∩ negs Q).card + 1 = n ∧
      ∃ c : ℂ, c ≠ 0 ∧ (P ∩ Q.image (fun y => c+c-y)).card = k+1 ∧
        ∀ b : ℂ, b ≠ 0 → (P ∩ Q.image (fun y => b+b-y)).card ≤ k+1 := by
  obtain ⟨h,ho,hn',hd,he⟩ := choose_order hk hn
  obtain ⟨A,a,hA⟩ := choose_sector ho hn' hd
  have hp := a.size (k := k)
  have hs : (marked A k).card = n := by omega
  refine ⟨marked A k,reverseCap (marked A k),A,hs,(reverse_size a.zero a.one).trans hs,
    a.away,subset_union_left,hA,?_,?_,a.defect (by omega),(reverse_mid a.zero a.one).trans hs,
    a.second _⟩
  · intro x hx
    exact ball_vertex (z := 0) (r := 1) hx (by rw [add_zero,a.norm hx])
      (fun y hy => by rw [add_zero,a.norm hy])
  rwa [a.directions,hA]

/-- The sharp examples satisfy all the original quantitative hypotheses
for every sufficiently large n and every integer D ≥ 2. -/
theorem direction_joint_second_sharp (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n) :
    ∃ (P Q V : Finset ℂ), P.card = n ∧ Q.card = n ∧ Disjoint P Q ∧ V ⊆ P ∧
      (∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ) ∧
      7*10^29*((D+1)/2)^9*n^5 ≤ V.card^7 ∧
      (crossCodes P Q).card + (if Even n then 1 else 0) = D*n ∧
      (∃ S ⊆ P ∪ Q, OnConic S ∧ S.card+(2*D-1) = (P ∪ Q).card ∧
        ∀ U ⊆ P ∪ Q, OnConic U → U.card ≤ S.card) ∧
      (P ∩ negs Q).card + 1 = n ∧
      ∃ c : ℂ, c ≠ 0 ∧ (P ∩ Q.image (fun y => c+c-y)).card = D ∧
        ∀ b : ℂ, b ≠ 0 → (P ∩ Q.image (fun y => b+b-y)).card ≤ D := by
  have hx := Nat.pow_le_pow_left (show D-1 ≤ D by omega) 2
  have hy : D ≤ D^2 := Nat.le_self_pow (by decide) _
  have hz := roomy hd hn
  obtain ⟨P,Q,V,hp,hq,hi,hs,hV,hv,hm,he,ht,hc⟩ :=
    direction_joint_second_family (show 1 ≤ D-1 by omega) (show (D-1)^2+3*(D-1)+6 ≤ n by omega)
  rw [show D-1+1 = D by omega] at hm hc
  rw [show 2*(D-1)+1 = 2*D-1 by omega] at he
  exact ⟨P,Q,V,hp,hq,hi,hs,hv,by rw [hV];exact crowd hd hn,hm,he,ht,hc⟩

end Directions
