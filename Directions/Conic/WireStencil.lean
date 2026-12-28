module

public import Directions.Conic.WireCompare

/-!
# Reading the two wings of a 194-point window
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
variable {F G H D E : ℕ → ℝ} {α β γ δ u₁ u₂ : ℝ}

def rightSeq (F : ℕ → ℝ) (i : ℕ) := dif F (96+i)
def leftSeq (F : ℕ → ℝ) (i : ℕ) := dif F (96-i)
def Climbs (F : ℕ → ℝ) := ∀ i≤192, 0<dif F i

theorem Climbs.less (h : Climbs F) (hi : i<j) (hj : j≤193) : F i<F j := by
  induction j, hi using Nat.le_induction with
  | base => exact sub_pos.mp (h i (by omega))
  | succ j _ ih => exact (ih (by omega)).trans (sub_pos.mp (h j (by omega)))

theorem Climbs.wings (h : Climbs F) (hc : Rec (dif F) α 192) (hn : dif F 96=1) :
    Wings (rightSeq F) (leftSeq F) α := by
  have hd : Rec (leftSeq F) α 96 := (hc.restrict (by decide : 96≤192)).turn
  refine ⟨⟨hc.translate (by decide : 96+96≤192),hn,fun i hi => h _ (by omega)⟩,
    ⟨hd,hn,fun i _ => h (96-i) (by omega)⟩,?_⟩
  have hh := hc 95 (by decide)
  change dif F 95+dif F 97 = α*dif F 96 at hh
  rw [hn,mul_one,add_comm] at hh
  exact hh

theorem reach_right (F : ℕ → ℝ) (n : ℕ) :
    reach (rightSeq F) n=F (97+n)-F 97 := by
  induction n with
  | zero => simp [reach]
  | succ n ih =>
    rw [reach,sum_range_succ,←reach,ih,rightSeq,dif,
      show 96+(n+1)=97+n by omega,show 97+n+1=97+(n+1) by omega]
    ring

theorem reach_left (F : ℕ → ℝ) (hn : n≤96) :
    reach (leftSeq F) n=F 96-F (96-n) := by
  induction n with
  | zero => simp [reach]
  | succ n ih =>
    rw [reach,sum_range_succ,←reach,ih (by omega),leftSeq,dif,show 96-(n+1)+1=96-n by omega]
    ring

theorem Fits.right (h : Fits (rightSeq F) (rightSeq G)) (h₀ : F 96=G 96) (h₁ : F 97=G 97)
    (hg : Climbs G) (hi : i≤4) :
    G 0≤F (96+i) ∧ F (96+i)≤G 193 := by
  have he := h.2
  rw [reach_right,reach_right] at he
  have a : 0<F 98-F 97 := h.1 1 le_rfl (by decide)
  have b : 0<F 99-F 98 := h.1 2 (by decide) (by decide)
  have c : 0<F 100-F 99 := h.1 3 (by decide) le_rfl
  have d := hg.less (by decide : 0<96) (by decide)
  have e := hg.less (by decide : 96<97) (by decide)
  norm_num at he
  interval_cases i <;> norm_num <;> constructor <;> linarith

theorem Fits.left (h : Fits (leftSeq F) (leftSeq G)) (h₀ : F 96=G 96) (h₁ : F 97=G 97)
    (hg : Climbs G) (hi : i≤4) :
    G 0≤F (93+i) ∧ F (93+i)≤G 193 := by
  have he := h.2
  rw [reach_left _ (by decide),reach_left _ (by decide)] at he
  have a : 0<F 96-F 95 := h.1 1 le_rfl (by decide)
  have b : 0<F 95-F 94 := h.1 2 (by decide) (by decide)
  have c : 0<F 94-F 93 := h.1 3 (by decide) le_rfl
  have d := hg.less (by decide : 97<193) (by decide)
  have e := hg.less (by decide : 96<97) (by decide)
  norm_num at he
  interval_cases i <;> norm_num <;> constructor <;> linarith

end Wiring

end Directions
