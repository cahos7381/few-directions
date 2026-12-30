module

public import Addenda.Results.PeakRealize

/-!
# Sharpness at the full cross-direction budget, for either parity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Peak Duo Third Trim LinearBound

variable {P Q V A B : Finset ℂ} {n D h k w : ℕ} {v : ℂ}

/-- The translated vertex supplies the even-size construction. -/
theorem direction_joint_even_peak (hk : 1 ≤ k) (hn : k^2+3*k+6 ≤ n)
    (hz : 525 < n+k*(k+1)+1) (ho : Even n) :
    ∃ (P Q V : Finset ℂ), P.card = n ∧ Q.card = n ∧ Disjoint P Q ∧
      V ⊆ P ∧ V.card = n-k ∧
      (∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ) ∧
      (crossCodes P Q).card = (k+1)*n ∧
      (∃ S ⊆ P ∪ Q, OnConic S ∧ S.card+(2*k+1) = (P ∪ Q).card ∧
        ∀ U ⊆ P ∪ Q, OnConic U → U.card ≤ S.card) ∧
      (P ∩ negs Q).card + 1 = n ∧
      ∃ c : ℂ, c ≠ 0 ∧ (P ∩ Q.image (fun y => c+c-y)).card = k+1 ∧
        ∀ b : ℂ, b ≠ 0 → (P ∩ Q.image (fun y => b+b-y)).card ≤ k+1 := by
  let h := n+k*(k+1)+1
  have he : Even (k*(k+1)) := by
    rcases Nat.even_or_odd k with e|e
    · exact e.mul_right _
    exact (e.add_one).mul_left _
  have hp : Odd h := (ho.add he).add_one
  let z := Apex.edge h
  have hh : 525 < h := hz
  have b : Peak.Base z h := ⟨hh,hp,Apex.edge_root (by omega)⟩
  have h₀ : h = n+k^2+k+1 := by unfold h;ring
  have h₁ : 1 ≤ k^2 := by exact Nat.one_le_pow _ _ hk
  obtain ⟨U,a,hU⟩ := b.select (k := k) (show 4 ≤ n-k by omega) (by omega) (fun h => by omega)
  have ha : (ringSet U z).card = n-k := a.ring_card.trans hU
  obtain ⟨hp,hq,hd,hi⟩ := a.sizes hk
  have hs : (shape U z k).card = n := by omega
  obtain ⟨hx,ht⟩ := a.peak hk
  refine ⟨shape U z k, Peak.rear (shape U z k) z,ringSet U z,hs,hq.trans hs,hd,
    subset_union_left,ha,?_,?_,a.defect hk (by omega),hi.trans hs,1/2,by norm_num,?_,ht⟩
  · intro x hx
    exact ball_vertex (z := 0) (r := 1) hx (by rw [add_zero,roots_unit b.pos (a.ring_sub hx)])
      (fun y hy => by rw [add_zero,roots_unit b.pos (a.ring_sub hy)])
  · have he := a.identity hk (by omega)
    rw [ha] at he
    linarith only [he,h₀,congrArg (· * k) (show n-k-1+1+k = n by omega)]
  rwa [show (1:ℂ)/2+1/2 = 1 by norm_num]

theorem direction_joint_peak_family (hk : 1 ≤ k) (hn : k^2+3*k+6 ≤ n)
    (hz : Even n → 525 < n+k*(k+1)+1) :
    ∃ (P Q V : Finset ℂ), P.card = n ∧ Q.card = n ∧ Disjoint P Q ∧
      V ⊆ P ∧ V.card = n-k ∧
      (∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ) ∧
      (crossCodes P Q).card = (k+1)*n ∧
      (∃ S ⊆ P ∪ Q, OnConic S ∧ S.card+(2*k+1) = (P ∪ Q).card ∧
        ∀ U ⊆ P ∪ Q, OnConic U → U.card ≤ S.card) ∧
      (P ∩ negs Q).card + 1 = n ∧
      ∃ c : ℂ, c ≠ 0 ∧ (P ∩ Q.image (fun y => c+c-y)).card = k+1 ∧
        ∀ b : ℂ, b ≠ 0 → (P ∩ Q.image (fun y => b+b-y)).card ≤ k+1 := by
  by_cases he : Even n
  · exact direction_joint_even_peak hk hn (hz he) he
  simpa only [ite_eq_right he,add_zero] using direction_joint_second_family hk hn

/-- All three quantities — conic defect, number of directions and
the second largest midpoint multiplicity — attain their bounds at once. -/
theorem direction_joint_peak_sharp (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n) :
    ∃ (P Q V : Finset ℂ), P.card = n ∧ Q.card = n ∧ Disjoint P Q ∧ V ⊆ P ∧
      (∀ x ∈ V, x ∈ (convexHull ℝ (V : Set ℂ)).extremePoints ℝ) ∧
      7*10^29*((D+1)/2)^9*n^5 ≤ V.card^7 ∧
      (crossCodes P Q).card = D*n ∧
      (∃ S ⊆ P ∪ Q, OnConic S ∧ S.card+(2*D-1) = (P ∪ Q).card ∧
        ∀ U ⊆ P ∪ Q, OnConic U → U.card ≤ S.card) ∧
      (P ∩ negs Q).card + 1 = n ∧
      ∃ c : ℂ, c ≠ 0 ∧ (P ∩ Q.image (fun y => c+c-y)).card = D ∧
        ∀ b : ℂ, b ≠ 0 → (P ∩ Q.image (fun y => b+b-y)).card ≤ D := by
  have hx := Nat.pow_le_pow_left (show D-1 ≤ D by omega) 2
  have hy : D ≤ D^2 := Nat.le_self_pow (by decide) _
  have hz := roomy hd hn
  obtain ⟨P,Q,V,hp,hq,hi,hs,hV,hv,hm,he,ht,hc⟩ :=
    direction_joint_peak_family (show 1 ≤ D-1 by omega) (show (D-1)^2+3*(D-1)+6 ≤ n by omega)
      (fun _ => by omega)
  rw [show D-1+1 = D by omega] at hm hc
  rw [show 2*(D-1)+1 = 2*D-1 by omega] at he
  exact ⟨P,Q,V,hp,hq,hi,hs,hv,by rw [hV];exact crowd hd hn,hm,he,ht,hc⟩

end Directions
