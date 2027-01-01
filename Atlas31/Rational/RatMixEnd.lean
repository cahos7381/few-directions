/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Rational.RatMixA
public import Atlas31.Rational.RatMixB
public import Atlas31.Rational.RatMixC
public import Atlas31.Rational.RatMixExterior
public import Critical31.Graph.CriticalMixedSeed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Classification for the two rational second radii. -/

open IndexedSpokes.RatWindow

namespace MixCert.Catalog

def Checked (f : ℕ → ℕ → V) : Prop :=
  ∃ (t : MixCert.Tree) (a : Marks) (u : List (V × Tree)),
    MixCert.verify graph true 21 [2,1,1] f t = true ∧
    attach Atlas.rational 21 [2,1,1] f t a = true ∧
    threeCheck Atlas.rational f u = true ∧
    exterior f = true

theorem checked2 {p : V} (hp : p ∈ first2) : Checked (firstStep 2 p) := by
  simp only [first2,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,tree20_checked,marks20_checked,three20_checked,by decide +kernel⟩
  · exact ⟨_,_,_,tree21_checked,marks21_checked,three21_checked,by decide +kernel⟩
  · exact ⟨_,_,_,tree22_checked,marks22_checked,three22_checked,by decide +kernel⟩
  · exact ⟨_,_,_,tree23_checked,marks23_checked,three23_checked,by decide +kernel⟩
  · exact ⟨_,_,_,tree24_checked,marks24_checked,three24_checked,by decide +kernel⟩

theorem checked3 {p : V} (hp : p ∈ first3) : Checked (firstStep 3 p) := by
  simp only [first3,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,tree30_checked,marks30_checked,three30_checked,by decide +kernel⟩
  · exact ⟨_,_,_,tree31_checked,marks31_checked,three31_checked,by decide +kernel⟩
  · exact ⟨_,_,_,tree32_checked,marks32_checked,three32_checked,by decide +kernel⟩
  · exact ⟨_,_,_,tree33_checked,marks33_checked,three33_checked,by decide +kernel⟩
  · exact ⟨_,_,_,tree34_checked,marks34_checked,three34_checked,by decide +kernel⟩

theorem start_checked {m : List ℕ} {w : Atlas.Chart} (H : Atlas.Complete m w)
    (hl : 2 ≤ n m 0) (h₁ : n m 1=1) (hq : (w 0 1).re=2 ∨ (w 0 1).re=3) :
    ∃ f, Fits [2,1,1] w f ∧ Checked f := by
  rcases hq with h|h
  · obtain ⟨p,hp,F⟩ := first_sound H.window hl h₁ H.many (lam:=2) (by simpa) first2_checked
    exact ⟨_,F,checked2 hp⟩
  obtain ⟨p,hp,F⟩ := first_sound H.window hl h₁ H.many (lam:=3) (by simpa) first3_checked
  exact ⟨_,F,checked3 hp⟩

end MixCert.Catalog

namespace Atlas

open MixCert.Catalog

theorem rational_mixed {m : List ℕ} {w : Chart} (H : Complete m w)
    (hl : 2 ≤ n m 0) (hr : n m 0 ≤ 3) (h1 : n m 1=1)
    (hq : (w 0 1).re=2 ∨ (w 0 1).re=3) : Listed rational (shape m w) := by
  obtain ⟨f,F,t,a,u,hv,hm,hc,_⟩ := start_checked H hl h1 hq
  rcases (show n m 0 = 2 ∨ n m 0 = 3 by omega) with h|h
  · have ha : MixCert.Active [2,1,1] m :=
      ⟨MixCert.first_prefix H.window hl h1 H.many,h.symm⟩
    exact attach_sound H ha F hv hm
  exact three_sound H (three_prefix H.window h h1 H.many) F hc

theorem rational_two_exterior {m : List ℕ} {w : Chart} (H : Complete m w)
    (hl : 4 ≤ n m 0) (hr : n m 0 ≤ 5) (h1 : n m 1=1)
    (hq : (w 0 1).re=2 ∨ (w 0 1).re=3) (hw : m.sum = n m 0+2) : False := by
  obtain ⟨f,F,_,_,_,_,_,_,he⟩ := start_checked H (by omega) h1 hq
  exact exterior_sound H hl hr h1 hw F he

end Atlas

end Directions.Critical
