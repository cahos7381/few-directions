module

public import Directions.Reduction.MiddlePinned

/-!
# The stationary median balances each pair of opposite rays
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Median

open scoped Classical
open Wiring Ungar
variable {P Q A B V : Finset ℂ} {x y z p q a b c : ℂ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

def right (P : Finset ℂ) (o : ℂ) (i : ℕ) :=
  P.filter fun x => o.re < x.re ∧ tick P o x = i

def left (P : Finset ℂ) (o : ℂ) (i : ℕ) :=
  P.filter fun x => x.re < o.re ∧ tick P o x = i

theorem enter (P : Finset ℂ) (a : ℂ) (i : ℕ) :
    Wiring.lower P (i+1) a \ Wiring.lower P i a = right P a i := by
  ext x
  simp only [right,mem_sdiff,Wiring.lower,mem_filter]
  rw [tick_symm P a x]
  by_cases hx : x∈P
  · simp only [hx,true_and,precedes]
    rcases lt_trichotomy a.re x.re with h|h|h
    · simp only [h,h.not_gt,false_and,true_and,false_or]
      omega
    · simp [h]
    simp [h,h.not_gt]
    omega
  simp [hx]

theorem leave (P : Finset ℂ) (a : ℂ) (i : ℕ) :
    Wiring.lower P i a \ Wiring.lower P (i+1) a = left P a i := by
  ext x
  simp only [left,mem_sdiff,Wiring.lower,mem_filter]
  rw [tick_symm P a x]
  by_cases hx : x∈P
  · simp only [hx,true_and,precedes]
    rcases lt_trichotomy x.re a.re with h|h|h
    · simp only [h,h.not_gt,false_and,true_and,or_false]
      omega
    · simp [h]
    simp [h,h.not_gt]
    omega
  simp [hx]

theorem Sharp.balance (H : Sharp P h) (ha : a∈P) (he : slot P 0 a=h) (hi : i<2*h) :
    (right P a i).card = (left P a i).card := by
  rw [←enter,←leave]
  exact card_sdiff_comm ((H.still ha he hi).trans (H.still ha he hi.le).symm)

def forward (P : Finset ℂ) (a x : ℂ) :=
  P.filter fun y => ∃ r : ℝ, 0 < r ∧ y-a=r • (x-a)
def backward (P : Finset ℂ) (a x : ℂ) :=
  P.filter fun y => ∃ r : ℝ, r < 0 ∧ y-a=r • (x-a)

def Balanced (P : Finset ℂ) (a : ℂ) : Prop :=
  a∈P ∧ ∀ x∈P, x≠a → (forward P a x).card=(backward P a x).card

theorem along (hp : sep P) (he : Edge P i a x) (hy : y∈P) :
    (y ≠ a ∧ tick P a y = i) ↔ ∃ r : ℝ, r ≠ 0 ∧ y-a = r • (x-a) := by
  constructor
  · rintro ⟨hy',h⟩
    have hf : Edge P i a y := ⟨he.fst,hy,hy'.symm,h⟩
    obtain ⟨r,hr⟩ := (code_eq_iff (sub_ne_zero.mpr hy') (sub_ne_zero.mpr he.ne.symm)).mp
      (by rw [←hp.code_at he,←hp.code_at hf,hf.same he])
    exact ⟨r,fun h => sub_ne_zero.mpr hy' (by rw [←hr,h,zero_smul]),hr.symm⟩
  rintro ⟨r,hr,heq⟩
  refine ⟨sub_ne_zero.mp (heq.symm ▸ smul_ne_zero hr (sub_ne_zero.mpr he.ne.symm)),?_⟩
  unfold tick slope
  rw [heq,code_smul _ hr]
  exact he.at_tick

end Median

end Directions
