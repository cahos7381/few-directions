/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Simplex.MixedSharpDigits

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! One variable-width box absorbs all horizontal and vertical translations. -/

namespace ComplexGap

namespace MixedSharp

open Wulff
open scoped Topology

variable {d r n b k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x : ℂ}

open TaperD

theorem seed (hb : 1≤b) (hq : (q 0:ℂ)=b) (w : Fin r → ℂ) (n : ℕ) (hh : 0<h) :
    ∃ Y : Finset ℂ,0∈Y ∧
      Y.card ≤ h^(r*(n+d).choose d)*b^(r*(n+d).choose (d+1)) ∧
      Moves Y (Y.card/h) (Wulff.directions q w n) := by
  let E := (univ : Finset (Fin r)) ×ˢ words d n
  let a := fun p : Fin r × Word d => w p.1/power q p.2
  let t := fun p : Fin r × Word d => h*b^(p.2 0)
  obtain ⟨Y,h₀,hY,hs⟩ := variable_box E a t (fun p => Nat.mul_pos hh (pow_pos hb _))
  refine ⟨Y,h₀,hY.trans_eq (width_count ..),?_⟩
  intro y hy
  obtain ⟨⟨i,x⟩,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨u,hu,j,hj,he⟩ := padded hb hq (mem_product.mp hi).2 (w i)
  change Step Y (Y.card/h) (w i/x)
  rw [he]
  exact digit_step hh (hs (i,u) (mem_product.mpr ⟨mem_univ _,hu⟩)) hj

def cap (d r b c m n : ℕ) :=
  let t := n + (m+1+d)
  t^(d+1)*((c*(n*n))^(r*t.choose d)*b^(r*t.choose (d+1)))*n^2

theorem cap_pos (d r m : ℕ) (hb : 1≤b) (hc : 1≤c) (hn : 1≤n) :
    0<cap d r b c m n := by
  unfold cap
  dsimp
  positivity

theorem blocks (D : Data S q r) (hb : 1≤b) (hq : (q 0:ℂ)=b)
    (hc : D.c≤c) (hm : D.m≤m) (hn : 1≤n) :
    ∃ Y : Finset ℂ,0∈Y ∧ (levels q n).card*Y.card*n^2 ≤ cap d r b c m n ∧
      Inner S q n (n*n) Y := by
  obtain ⟨Y,h₀,hY,h⟩ := seed hb hq D.w (D.m+(n+1))
    (Nat.mul_pos D.pos (Nat.mul_pos hn hn))
  refine ⟨Y,h₀,?_,D.inner h⟩
  let t := n+(m+1+d)
  have hu : (levels q n).card≤t^(d+1) :=
    (Wulff.count q n).trans ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (by unfold t;omega) _))
  have ht : D.m+(n+1)+d≤t := by unfold t;omega
  have he : 0<c*(n*n) := Nat.mul_pos (D.pos.trans_le hc) (Nat.mul_pos hn hn)
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul hu
  apply hY.trans
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hc) _).trans
    (Nat.pow_le_pow_right he (Nat.mul_le_mul_left r (Nat.choose_le_choose _ ht))))
    (Nat.pow_le_pow_right hb (Nat.mul_le_mul_left r (Nat.choose_le_choose _ ht)))

end MixedSharp

end ComplexGap

end Directions.Critical
