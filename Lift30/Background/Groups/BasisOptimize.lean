module

public import Lift30.Background.Groups.BasisTurn

/-!
# Optimizing the two end blocks for each parity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Full

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M L₀ : ℕ}

def band (n : ℕ) := 2*((n+2)^2/8)-5
def oddBound (n : ℕ) := 2*((n+3)^2/8)-9

theorem maximize (n : ℕ) : (n+2-2*(n/4+1))*(n/4+1)=(n+2)^2/8 := by
  have hh : ∃ q r, r≤3 ∧ n=4*q+r := ⟨n/4,n%4,by omega,by omega⟩
  obtain ⟨q,r,hr,rfl⟩ := hh
  rw [show (4*q+r)/4=q by omega,show 4*q+r+2-2*(q+1)=2*q+r by omega]
  have he : (4*q+r+2)^2=8*((2*q+r)*(q+1))+(r+2)^2-8*r := by
    rw [Nat.eq_sub_of_add_eq (by ring : (4*q+r+2)^2+8*r=8*((2*q+r)*(q+1))+(r+2)^2)]
  rw [he]
  interval_cases r <;> norm_num <;> omega

theorem quadratic (hn : 8≤n) (hl : 2*n≤m+3) (hu : m≤band n) :
    ∃ A, FullModel A n m (n/4+1) := by
  apply model (by omega) (by omega) hl
  rw [maximize]
  unfold band at hu
  omega

theorem quadratic_odd (hn : 7≤n) (hl : 2*n≤m+3) (hm : m%2=1)
    (hu : m≤oddBound n) : ∃ A, FullModel A n m ((n+1)/4+1) := by
  have he := maximize (n+1)
  rw [show n+1+2=n+3 by omega] at he
  have h := odd_model (a:=(n+1)/4+1) (n:=n) (d:=(m+3)/2)
    (by omega) (by omega) (by omega) (by rw [he];unfold oddBound at hu;omega)
  rwa [show 2*((m+3)/2)-3=m by omega] at h

end Turn.Full

end Directions
