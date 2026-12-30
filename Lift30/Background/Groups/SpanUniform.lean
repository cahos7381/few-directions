module

public import Lift30.Background.Groups.SpanPitch

/-!
# An all-length quadratic interval with leading constant six over twenty-three
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Join

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Full
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {s z M L₀ : ℕ}

def Fits (n m : ℕ) :=
  m≤Full.band n ∨ m%2=1 ∧ m≤Full.oddBound n ∨
  m%2=1 ∧ m+63≤reach n ∨ m%2=0 ∧ m+60≤reach (n-1)

theorem even_high (hn : 66≤n) (hl : 2*n≤m+3) (hm : Full.band n<m) (he : m%2=0)
    (hu : m+60≤reach (n-1)) : ∃ C, FullModel C n m (pitch (n-1)) := by
  obtain ⟨ha,hb,-⟩ := pick (n:=n-1) (by omega)
  unfold reach at hu
  obtain ⟨C,hC,hc⟩ := nine (b:=spine (n-1)) (w:=m/2-1) ha (by omega) hm (by omega) (by omega)
  have h := hC.even (n:=n-1) (by omega) (by omega)
  rwa [show n-1+1=n by omega,show 2*(m/2-1)+2=m by omega] at h

theorem odd_high (hn : 66≤n) (hl : 2*n≤m+3) (hm : Full.band n<m) (he : m%2=1)
    (hu : m+63≤reach n) : ∃ C, FullModel C n m (pitch n) := by
  obtain ⟨ha,hb,-⟩ := pick (n:=n) (by omega)
  unfold reach at hu
  obtain ⟨C,hC,hc⟩ := nine (w:=(m+1)/2) ha hb.le hm (by omega) (by omega)
  have h := hC.full (n:=n) (by omega) (by omega)
  rwa [show 2*((m+1)/2)-1=m by omega] at h

theorem smooth (hn : 66≤n) (hu : 23*(m+198)≤6*(n+2)^2) : Fits n m := by
  by_cases he : m%2=0
  · have ht := rounded (n:=n-1) (by omega)
    rw [show n-1+3=n+2 by omega] at ht
    exact .inr (.inr (.inr ⟨he,by omega⟩))
  have ht := rounded (n:=n) (by omega)
  have : 6*(n+2)^2+69≤6*(n+3)^2 := by nlinarith
  exact .inr (.inr (.inl ⟨by omega,by omega⟩))

theorem fitted (hn : 66≤n) (hl : 2*n≤m+3) (hu : Fits n m) :
    ∃ a A, 3≤a ∧ n≤23*a+21 ∧ FullModel A n m a := by
  by_cases hm : m≤Full.band n
  · obtain ⟨A,hA⟩ := quadratic (by omega) hl hm
    exact ⟨_,_,by omega,by omega,hA⟩
  rcases hu with h|⟨hh,h⟩|⟨hh,h⟩|⟨hh,h⟩
  · contradiction
  · obtain ⟨A,hA⟩ := quadratic_odd (by omega) hl hh h
    exact ⟨_,_,by omega,by omega,hA⟩
  · obtain ⟨A,hA⟩ := odd_high hn hl (by omega) hh h
    have := pick (n:=n) (by omega)
    exact ⟨_,_,by omega,by omega,hA⟩
  obtain ⟨A,hA⟩ := even_high hn hl (by omega) hh h
  have := pick (n:=n-1) (by omega)
  exact ⟨_,_,by omega,by omega,hA⟩

end Turn.Join

end Directions
