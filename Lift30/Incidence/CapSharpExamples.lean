/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpFewer

/-!
# Upper bounds for the minimum with many exceptional pairs
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound
variable {h k d B n a m : ℕ} {p : ℂ} {P Q A Y : Finset ℂ}

/-- An adjacent-tangent packing gives a uniform construction in general position. -/
theorem upper_gp (hk : 1 ≤ k) (hn : 32*k ≤ n) :
    ∃ P A : Finset ℂ, P.card = n ∧ General P ∧
      (lines P).card + 2*k*(k+1)+2*k ≤ (k+1)*n + (k+1)*(n%2) ∧
      A ⊆ P ∧ OnConic A ∧ A.card+2*k=n ∧
      ∀ Y ⊆ P, A.card ≤ Y.card → OnConic Y → Y=A := by
  let a := n-2*k
  let h := a+n%2
  have hh : 30*k ≤ h := by unfold h a;omega
  have he : Even h := by rw [Nat.even_iff];unfold h a;omega
  obtain ⟨P,g⟩ := tangent_pack (by omega) he hh
  obtain ⟨Q,A,r⟩ := g.reduce (a := a) (by unfold a;omega) (by unfold h;omega)
  obtain ⟨hg,hm,hu⟩ := r.gp
  have hn' : a+2*k=n := by unfold a;omega
  refine ⟨Q,A,r.size.trans hn',hg,?_,r.sub,r.onCircle,by rw [r.polygon,hn'],hu⟩
  have hl : h+2*k = n+n%2 := by unfold h;omega
  linarith only [hm,congrArg ((k+1)*·) hl]

/-- The same packings with the centre, allowing three points per line. -/
theorem upper_three (hk : 1 ≤ k) (hn : 32*k+1 ≤ n) :
    ∃ P A : Finset ℂ, P.card = n ∧ LineBound P 3 ∧
      (lines P).card + (2*k+1)*(k+1)+2*k ≤ (k+1)*n + (k+1)*((n-1)%2) ∧
      A ⊆ P ∧ OnConic A ∧ A.card+(2*k+1)=n ∧
      ∀ Y ⊆ P, A.card ≤ Y.card → OnConic Y → Y=A := by
  let a := n-(2*k+1)
  let h := a+(n-1)%2
  have hh : 30*k ≤ h := by unfold h a;omega
  have he : Even h := by rw [Nat.even_iff];unfold h a;omega
  obtain ⟨P,g⟩ := tangent_pack (by omega) he hh
  obtain ⟨Q,A,r⟩ := g.reduce (a := a) (by unfold a;omega) (by unfold h;omega)
  have hn' : a+(2*k+1)=n := by unfold a;omega
  refine ⟨insert 0 Q,A,?_,r.centered,?_,r.sub.trans (subset_insert ..),
    r.onCircle,by rw [r.polygon,hn'],r.unique⟩
  · rw [card_insert_of_notMem r.zero,r.size]
    omega
  have hl : h+(2*k+1) = n+(n-1)%2 := by unfold h;omega
  linarith only [r.count,congrArg ((k+1)*·) hl]

/-- On the indicated progression the six-chord rotation orbit saves ten more
directions per pair. -/
theorem upper_six (hm : 0 < m) (ho : Odd m) (hk : k ≤ m) (hn : n = 30*m+(2*k+1)) :
    ∃ P A : Finset ℂ, P.card = n ∧ LineBound P 3 ∧
      (lines P).card + (2*k+1)*(k+1)+12*k ≤ (k+1)*n ∧
      A ⊆ P ∧ OnConic A ∧ A.card+(2*k+1)=n ∧
      ∀ Y ⊆ P, A.card ≤ Y.card → OnConic Y → Y=A := by
  obtain ⟨P,g⟩ := six_pack hm ho hk
  have hs := card_roots (by omega : 0 < 30*m)
  refine ⟨insert 0 P,roots (30*m),?_,g.centered,?_,g.sub.trans (subset_insert ..),
    g.onCircle,by rw [hs,hn],by rw [hs];exact g.unique⟩
  · rw [card_insert_of_notMem g.zero,g.size]
    omega
  rw [card_lines,g.same,←card_lines,hn]
  linarith only [g.count]

end Directions.BandGap.Lift.CapSharp
