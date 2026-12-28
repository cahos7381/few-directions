module

public import Directions.NearMinimum.ObservationThreshold

/-!
# A superlinear direction bound without any shape hypothesis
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
namespace Sample
variable (cfg : Sample P I T V)
include cfg

theorem uses : Uses I T V (lines P) := by
  intro i hi p hp x hx
  exact mem_image.mpr ⟨(x,p),mem_offDiag.mpr ⟨Tri.mem (cfg.triangles _ hi) hx,
    cfg.sub i hi hp,fun he => cfg.legal i hi p hp ((show x=p from he) ▸ hx)⟩,rfl⟩

theorem directions (hc : NoSix P) (hs : Stabbing I T P h) (hz : Uses I T V Z)
    (hm : I.card*P.card ≤ g*mass I V) (hh : 0<h) (hg : 0<g)
    (hd : Z.card ≤ m) (ht : P.card ≤ m) (hr : P.card ≤ B*I.card) (hn : 0<P.card) :
    P.card^16 ≤ 2^63*B^14*g^20*m^15*h^10 := by
  rcases cfg.threshold (show Sparse P 2 from hc) hs hz hm hh hg hd ht hr hn with he|he
  · have hb : 0<B := Nat.pos_of_mul_pos_right (hn.trans_le hr)
    calc
      _ ≤ P.card^20 := Nat.pow_le_pow_right hn (by decide)
      _ = (P.card^4)^5 := by ring
      _ ≤ (512*B^2*g^4*m^3*h^2*2)^5 := Nat.pow_le_pow_left he _
      _ = 2^50*B^10*g^20*m^15*h^10 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hb (by decide)))))
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hn 2)
  linarith only [he,Nat.mul_le_mul_left (B^14*g^20*m^15*h^10) (additive_small cfg.gen hc)]

end Sample

end Observers

end Directions
