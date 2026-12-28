module

public import Directions.NearMinimum.SpreadScale

/-!
# A density-sensitive bound before optimizing the incidence exponents
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}

theorem combine (hr : 0 < r) (hh : r ≤ 4*H^2) (hj : n ≤ J*r) (h₁ : 4640*q*r ≤ m)
    (hl : m ≤ 2*N) (ht : H^2*N ≤ H^2*W + 290*q*r^2)
    (hk : W^2 ≤ K*(r*n+3200002*J*r^2)) :
    m^2 ≤ 51200048*K*J*r^2 := by
  have hu : N ≤ W + 1160*q*r := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < H^2 by omega)
    linarith only [ht,Nat.mul_le_mul_left (290*q*r) hh]
  have hm : m ≤ 4*W := by linarith only [h₁,hl,hu]
  linarith only [Nat.pow_le_pow_left hm 2,hk,Nat.mul_le_mul_left (K*r) hj]

def Plentiful (m r n : ℕ) := 8*n ≤ m ∧ 46400^2*r^2*n ≤ m^2

theorem Diagram.bound (a : Diagram P I) (ho : O ⊆ P) (hn : 0<O.card)
    (hr : 0<I.card) (hs : ∀ i ∈ I, V i ⊆ O) (hu : a.Clean V)
    (hf : Diffuse a V O.card) (hm : Plentiful (mass I V) I.card O.card)
    (sz : Rich.Estimate s α β c) (he : 8*α ≤ s) (hp : 0<α) (hc : 10 ≤ c)
    (hl : c ≤ J) (hj : O.card ≤ J*I.card)
    (hmain : c^s*O.card^β ≤ J^s*I.card^(2*α))
    (hrest : c^3*O.card^2*(100*O.card) ≤ J^5*I.card^2) :
    (mass I V)^2 ≤ 51200048*(a.spectrum V).card*J*I.card^2 := by
  obtain ⟨H,hH,hlo,hhi,_⟩ := roots hr
  obtain ⟨u,_,_,_,h₁,h₂⟩ := roots hn
  let q := 5*(u+1)
  have hq : q^2 ≤ 100*O.card := by unfold q;linarith only [h₂]
  obtain ⟨U,hh,hs',hl'⟩ := prune a hf hm.1 ho hn hr hs h₁
  have hac : a.Clean U := fun i hi p h => hu _ hi _ (hh i hi h)
  have ha : Rich.Scale s α β c O.card q I.card H J :=
    ⟨he,hp,hc,hl,by omega,hlo,hH,hmain,(Nat.mul_le_mul_left _ hq).trans hrest⟩
  obtain ⟨W,hw,hw'⟩ := a.sweep hac ho (fun i h => (hh i h).trans (hs i h))
    hs' (by unfold q;omega : 1 ≤ q) hh sz ha
  refine combine hr hhi hj ?_ hl' hw hw'
  apply Tenth.monotone_pow (by decide : 2 ≠ 0)
  change (4640*q*I.card)^2 ≤ (mass I V)^2
  linarith only [Nat.mul_le_mul_left (I.card^2) hq,hm.2]

end Spread

end Views

end Directions
