module

public import Directions.Conic.WirePiece
public import Directions.Occupancy.Rigidity

/-!
# Rational parametrization by the slope through a path origin
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {Q : ℕ → ℂ} {H : Coeff} {u₁ v₁ : Quad ℝ} {F : ℕ → ℝ}


namespace Pencil

def dx (H : Coeff) (p : ℂ) := 2*H 0*p.re + H 1*p.im + H 3
def dy (H : Coeff) (p : ℂ) := 2*H 2*p.im + H 1*p.re + H 4
def den (H : Coeff) : Quad ℝ := ⟨H 2,H 1,H 0⟩
def num (H : Coeff) (p : ℂ) : Quad ℝ :=
  ⟨p.re*H 2,p.re*H 1-dy H p,p.re*H 0-dx H p⟩
def vertical (H : Coeff) (p : ℂ) : Quad ℝ :=
  ⟨-H 2*dy H p,-2*H 2*dx H p,H 0*dy H p-H 1*dx H p⟩

theorem pencil_eq (hp : eval p H = 0) (hx : eval x H = 0) (hne : x.re≠p.re) :
    let t := slope p x
    x.re*(den H).eval t=(num H p).eval t ∧ dy H x*(den H).eval t=(vertical H p).eval t := by
  let t := slope p x
  have hs : x.im = p.im + t*(x.re-p.re) := by
    have he : t=(x.im-p.im)/(x.re-p.re) := by
      rw [show t=slope p x from rfl,slope,chart_slope (show (x-p).re ≠ 0 from sub_ne_zero.mpr hne),
        sub_re,sub_im]
    linarith [(eq_div_iff (sub_ne_zero.mpr hne)).mp he]
  change quadValue _ _ _ _ _ _ _=0 at hp hx
  unfold quadValue at hp hx
  rw [hs] at hx
  have hf : (x.re-p.re)*(den H).eval t = -(dx H p+dy H p*t) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    simp only [den,Quad.eval,dx,dy]
    linear_combination hx - hp
  change x.re*(den H).eval t=(num H p).eval t ∧ dy H x*(den H).eval t=(vertical H p).eval t
  simp only [num,vertical,den,Quad.eval,dx,dy,hs] at hf ⊢
  constructor
  · linear_combination hf
  linear_combination (H 1+2*H 2*t)*hf

theorem leading (hh : H≠0) (hg : General X)
    (hz : ∀ x∈X, eval x H=0) (hn : 3≤X.card)
    (h₂ : H 2=0) (h₁ : H 1=0) (h₀ : H 0=0) : False := by
  have he (x) (hx : x∈X) : H 3*x.re+H 4*x.im+H 5=0 := by
    have ha : quadValue (H 0) (H 1) (H 2) (H 3) (H 4) (H 5) x=0 := hz x hx
    simpa [quadValue,h₂,h₁,h₀] using ha
  by_cases hd : H 3≠0 ∨ H 4≠0
  · have := hg.line_card hd he
    omega
  push Not at hd
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<X.card)
  have h₅ : H 5=0 := by simpa [hd.1,hd.2] using he x hx
  apply hh
  funext i
  fin_cases i <;> simp [h₂,h₁,h₀,hd.1,hd.2,h₅]

end Pencil

def trackDiag (u v : Quad ℝ) : Quad ℝ :=
  ⟨Fraction.A u v,2*Fraction.B u v,Fraction.C u v⟩

def trackSlope (u v : Quad ℝ) : Quad ℝ := ⟨0,Fraction.A u v,Fraction.B u v⟩

def Sorted (F : ℕ → ℝ) (m : ℕ) := ∀ i j, i<j → j≤m → F i<F j

def Runs (Q : ℕ → ℂ) (m : ℕ) :=
  Sorted (re ∘ Q) m ∨ Sorted (fun i => -(Q i).re) m

theorem runs_of_order (hi : ∀ i j, i<j → j≤m → (Q i).re≠(Q j).re)
    (ho : Sorted F m) (hv : Fixed F m v₁.eval) (hd : Fixed F m (trackDiag u₁ v₁).eval)
    (hs : Fixed F m (trackSlope u₁ v₁).eval)
    (hq : ∀ i≤m, QuadraticSample u₁ v₁ (F i,(Q i).re)) : Runs Q m := by
  let T := (range (m+1)).image fun i => (F i,(Q i).re)
  have hm (i) (h : i≤m) : (F i,(Q i).re) ∈ T := mem_image_of_mem _ (mem_range.mpr (by omega))
  have ht : ∀ p∈T, QuadraticSample u₁ v₁ p := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact hq _ (Nat.le_of_lt_succ (mem_range.mp hj))
  have ht' : Fraction.diag u₁ v₁ = (trackDiag u₁ v₁).eval := by
    ext x
    simp only [trackDiag,Quad.eval,Fraction.diag,Fraction.form]
    ring
  have ht'' : Fraction.slope u₁ v₁ = (trackSlope u₁ v₁).eval := by
    ext x
    simp [trackSlope,Quad.eval,Fraction.slope]
  rcases Fraction.ordered_of_signs ht (hv.sign _) (by rw [ht'];exact hd.sign _)
      (by rw [ht''];exact hs.sign _) with h|h
  · exact .inl fun i j hij hj => lt_of_le_of_ne
      (h _ (hm i (by omega)) _ (hm j hj) (ho _ _ hij hj).le) (hi _ _ hij hj)
  exact .inr fun i j hij hj => neg_lt_neg (lt_of_le_of_ne
    (h _ (hm i (by omega)) _ (hm j hj) (ho _ _ hij hj).le) (hi _ _ hij hj).symm)

end Wiring

end Directions
