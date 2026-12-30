module

public import Addenda.Limits.FreeFace

/-!
# Three substitutions on each face detect differences of exponents
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Generic

open Atoms Frequency Tangencies
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}

def pos (L : Mark → ℂ → ℤ) (x : ℂ) := L (x,true)

def color (Y : Finset ℂ) (L : Mark → ℂ → ℤ) (x : ℂ) := x / dot Y id (pos L x)

theorem norm_dot (hh : 0 < h) (hy : Y ⊆ roots h) (e : ℂ → ℤ) : ‖dot Y id e‖ = 1 := by
  rw [dot,norm_prod]
  exact prod_eq_one fun y hy' => by rw [norm_zpow,id_eq,roots_unit hh (hy hy'),one_zpow]

theorem Chart.unit (g : Chart m h p Y X r W L) (hx : x ∈ X) :
    ‖color Y L x‖ = 1 := by
  rw [color,norm_div,roots_unit g.ref.pos (g.tile.sub hx),norm_dot g.ref.pos g.ref.sub,div_one]

theorem evaluate (hz : z ∈ Y) (e : ℂ → ℤ) :
    dot Y (test z) e = (-2:ℂ)^e z / dot Y id e := by
  have hv (y) : test z y ^ e y = (if y=z then (-2:ℂ)^e y else 1) / y^e y := by
    rw [test,div_zpow]
    split <;> simp
  rw [dot,prod_congr rfl (fun i (_ : i ∈ Y) => hv i),prod_div_distrib,prod_ite_eq',ite_eq_left hz]
  rfl

theorem Setup.test_sum (g : Setup h p Y X r W L) (ht : t ∈ Y) (hm : low L X t d')
    (hz : z ∈ Y.erase t) :
    ∑ x ∈ layer X L t d' true, (W x:ℂ)*color Y L x*(-2:ℂ)^(pos L x z) = 0 := by
  have hs := sound_id g.ref.pos g.ref.sub
  rw [←g.face_zero ht hm (sound_test hs z) (test_zero g.ind.size hs ht hz)]
  apply sum_congr rfl
  intro x hx
  rw [evaluate (mem_erase.mp hz).2,color,pos]
  ring

theorem Setup.nonconstant (g : Setup h p Y X r W L) (ht : t ∈ Y) (hm : low L X t d')
    (hc : ∀ x ∈ layer X L t d' true, ∀ y ∈ Y, pos L x y = e y) : False := by
  have hs := sound_id g.ref.pos g.ref.sub
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Y.erase t).card by
    rw [card_erase_of_mem ht,g.ind.size];decide)
  have h₁ := g.tile.side (filter_subset ..) (g.begins ht hm) true
  have h₂ := dot_ne (sound_test hs z) e
  apply mul_ne_zero h₁ h₂
  rw [sum_mul,←g.face_zero ht hm (sound_test hs z) (test_zero g.ind.size hs ht hz)]
  apply sum_congr rfl
  intro x hx
  have ha : dot Y (test z) e = dot Y (test z) (pos L x) :=
    prod_congr rfl fun y hy => by rw [hc x hx y hy]
  rw [ha,pos]
  rfl

end Generic

end Trace

end Directions
