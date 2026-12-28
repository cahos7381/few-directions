module

public import Directions.NearMinimum.JointLinear

/-!
# Sharp conic stability from arbitrary distinct triangles
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Observers

open Corners Grid Views Views.Spread Dilations
open scoped Classical

variable {P S O X Y : Finset ℂ} {a b d : Tri} {p q x y u v z w : ℂ}
    {I J : Finset ℕ} {V U : ℕ → Finset ℂ} {T : ℕ → Tri}
    {i j n m N r c K L H h g B M : ℕ} {k : Key} {F : PlaneMap}
    {e f : ℕ × ℂ}
    {D : Finset ℝ} {Z : Finset Direction} {A b₀ H₀ : ℕ}
    {G W : ℕ → Finset ℂ} {R J₀ C : ℕ}

def jointFactor (B g C h : ℕ) := 2^19*B^4*g^8*C^6*h^4

def stabLimit (B g C h : ℕ) := max (linearLimit B (2*g) (64*B^2*g^2*C^3*h^2))
    (max (10^27*(jointFactor B g C h)^11*C^5) (9000000*C^7))

namespace Sample
variable (cfg : Sample P I T V)
include cfg

theorem sharp (hm : I.card*P.card ≤ g*mass I V) (hr : P.card ≤ B*I.card)
    (hs : Stabbing I T P h) (hh : 0<h) (hg : 0<g) (hd : 2≤C)
    (hk : (lines P).card ≤ C*P.card) (hn : stabLimit B g C h < P.card) :
    ∃ X ⊆ P, OnConic X ∧ P.card ≤ X.card+2*(C-1) ∧
      ∀ Y ⊆ P, OnConic Y → 2*C+2 < Y.card → Y ⊆ X := by
  have h₀ := (Nat.zero_le _).trans_lt hn
  obtain ⟨h₁,h₂,h₃⟩ := (max_lt_iff.trans (and_congr_right' max_lt_iff)).mp hn
  have hc : 0<C := by omega
  have hb : 0<B := Nat.pos_of_mul_pos_right (h₀.trans_le hr)
  have hf : 0<jointFactor B g C h := by unfold jointFactor;positivity
  obtain ⟨X,hx,ht⟩ := cfg.joint_stabbing hm hr hs cfg.uses hh hg hc hk h₁
  apply principal cfg.gen hf hd h₂.le h₃.le hk hx.sub hx.conic
  have hi : 0<I.card := Nat.pos_of_mul_pos_left (h₀.trans_le hr)
  have hu : P.card ≤ jointFactor B g C h*X.card := by
    apply Nat.le_of_mul_le_mul_left _ hi
    exact (ht.trans (Nat.mul_le_mul_left _ (onTrace_bound ..))).trans_eq
      (by unfold jointFactor;ring)
  exact hu.trans_lt (Nat.mul_lt_mul_of_pos_right
    (by linarith only [Nat.pow_le_pow_right hf (by decide : 1≤3),hf] :
      jointFactor B g C h < 1024*(jointFactor B g C h)^3)
    (Nat.pos_of_mul_pos_left (h₀.trans_le hu)))

end Sample

end Observers

end Directions
