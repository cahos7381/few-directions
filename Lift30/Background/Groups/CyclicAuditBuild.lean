module

public import Lift30.Background.Groups.CyclicAuditExamples
public import Lift30.Background.Groups.CyclicAuditLimit

/-!
# Three consecutive vertices suffice throughout the high spectrum for n at most seven
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Mask

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M s z offset fuel mask rem : ℕ}
theorem seven (hg : IsPrimitiveRoot g N) (hp : 0<N) (hl : 11≤m)
    (h : Table 7 m N) : Has g N 7 m 3 := by
  unfold Table at h
  rw [show Nat.choose 7 2=21 by decide] at h
  by_cases hm : m=21
  · subst m
    rcases show N=28 ∨ N=29 ∨ N=30 ∨ 31≤N by omega with rfl|rfl|rfl|hu
    · exact seven_28 hg
    · exact seven_29 hg
    · exact seven_30 hg
    exact many hg hu
  by_cases he : m=20 ∧ N=24
  · obtain ⟨rfl,rfl⟩ := he
    exact seven_24 hg
  by_cases he' : m=19 ∧ N=20
  · obtain ⟨rfl,rfl⟩ := he'
    exact seven_20 hg
  obtain ⟨S,hS,ha,hc,hd⟩ := (jamison_three_free (m:=m) (t:=4)
    (by decide) hp hg (by omega)).mpr (by omega)
  exact ⟨S,hS,(image_mono (g^·) (range_mono (by decide : 3≤4))).trans ha,hc,hd⟩

theorem build (hn : 5≤n) (hu : n≤7) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hl : 2*n≤m+3) (h : Table n m N) : Has g N n m 3 := by
  interval_cases n
  · unfold Table at h
    rw [show Nat.choose 5 2=10 by decide] at h
    exact (jamison_two_free (t:=3) (by decide) hp hg (by omega)).mpr (by omega)
  · unfold Table at h
    rw [show Nat.choose 6 2=15 by decide] at h
    exact (jamison_three_free (t:=3) (by decide) hp hg (by omega)).mpr (by omega)
  exact seven hg hp (by omega) h

theorem has_exact (hn : 5≤n) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (h : Has g N n m 3) : Order n m N := by
  obtain ⟨S,-,-,hc,hd,he⟩ := host_exact hn (by decide) hp hg h
  exact ⟨S,hc,hd,he⟩

theorem precise (hn : 5≤n) (hu : n≤7) (hp : 0<N) (hl : 2*n≤m+3) :
    Order n m N ↔ Table n m N := by
  constructor
  · rintro ⟨S,rfl,rfl,he⟩
    exact necessary hp he.fits
  have hg := Complex.isPrimitiveRoot_exp N hp.ne'
  exact fun h => has_exact hn hp hg (build hn hu hp hg hl h)

end Turn.Mask

end Directions
