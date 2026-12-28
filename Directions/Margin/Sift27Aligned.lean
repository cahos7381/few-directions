module

public import Directions.Margin.Sift27Tripod
public import Directions.Conic.LoomSparse

/-!
# A common row of the parallel-pair relation determines distinct original anchors
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a b c d u v w x y z : ℂ} {k t : ℝ}
variable {s : ℂ → ℂ} {x' y' z' : ℂ}
open Dilations
variable {E F : Finset (ℂ × ℂ)} {K D₀ : ℕ} {Q : Finset Five}
variable {f g h : ℂ → ℂ} {i j l : ℂ}
open Wiring.Sectors

def curveLimit (K : ℕ) := max (10^27*K^11*2^5) (9000000*2^7)

theorem exclude_conic (hg : General P) (hp : 0 < P.card)
    (hm : (lines P).card ≤ 2*P.card) (hc : ¬Chief P 2) (hn : curveLimit K ≤ P.card)
    (hsub : A ⊆ P) (hd : P.card ≤ K*A.card) : ¬ OnConic A := by
  intro h
  have hk := Nat.pos_of_mul_pos_right (hp.trans_le hd)
  have h₁ := Nat.le_self_pow (by decide : 3 ≠ 0) K
  have he : P.card < 1024*K^3*A.card := by
    linarith only [hp,hd,Nat.mul_le_mul_right A.card h₁]
  exact hc (Views.Spread.principal hg hk (le_refl 2) (max_le_iff.mp hn).1
    (max_le_iff.mp hn).2 hm hsub h he)

structure Parallel (P : Finset ℂ) (E : Finset (ℂ × ℂ))
    (f g h : ℂ → ℂ) : Prop where
  sub : E ⊆ P ×ˢ P
  orient : (∀ x, f x = x) ∨ ∀ x, g x = x
  frame : ∀ {x y}, (x,y) ∈ E → Frame P (f x) (g x) y (h y)
  align : ∀ {x y}, (x,y) ∈ E → Align (f x) (g x) y (h y)

theorem Parallel.left (p : Parallel P E f g h) (hg : General P)
    (hi : (i,y) ∈ E) (hj : (j,y) ∈ E) (hne : i ≠ j) :
    f i ≠ f j := by
  intro he
  rcases p.orient with h₁|h₁
  · exact hne (by simpa only [h₁] using he)
  have hi' := p.frame hi
  have hj' := p.frame hj
  have hc := p.align hi
  have hd := p.align hj
  rw [he] at hc
  have ht : det (h y - g i) (h y - g j) ≠ 0 := by
    have hu := hg.turn_ne hi'.extra hi'.move hj'.move hi'.uz.symm hj'.uz.symm
      (by simpa only [h₁] using hne : g i ≠ g j)
    rwa [show det (h y - g i) (h y - g j) = turn (h y) (g i) (g j) by
      simp only [turn,det,sub_im,sub_re]; ring]
  apply (sub_ne_zero.mpr hj'.xy.symm)
  exact zero_by_basis ht (by rw [det_reverse,show det _ _ = 0 from hc,neg_zero])
    (by rw [det_reverse,show det _ _ = 0 from hd,neg_zero])

end Directions.BandGap.Sift
