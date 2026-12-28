module

public import Directions.NearMinimum.ObservationBlocks

/-!
# Compressing dense data with an average line intersection bound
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

theorem palette (hz : Uses I T V Z) : (observations I T V).card ≤ Z.card^3 := by
  have hu : observations I T V ⊆ Z ×ˢ Z ×ˢ Z := by
    intro k hk
    obtain ⟨i,hi,hk⟩ := mem_biUnion.mp hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    have hc := hz i hi p hp
    exact mem_product.mpr ⟨hc _ (by simp [Tri.pts]),mem_product.mpr
      ⟨hc _ (by simp [Tri.pts]),hc _ (by simp [Tri.pts])⟩⟩
  apply (card_le_card hu).trans_eq
  rw [card_product,card_product]
  ring

namespace Sample
variable (cfg : Sample P I T V)
include cfg

theorem compress (hs : Stabbing I T P h) (hz : Uses I T V Z)
    (hm : I.card*P.card ≤ g*mass I V) (hh : 0<h) (hg : 0<g)
    (hd : Z.card ≤ m) (hr : r ≤ I.card) (ht : r ≤ m) :
    ∃ U, Sample P I T U ∧ (∀ i, U i ⊆ V i) ∧ I.card*P.card ≤ 2*g*mass I U ∧
      (observations I T U).card*r^2 ≤ 64*g^2*m^3*h^2 := by
  by_cases hb : r ≤ 8*(g*h)
  · refine ⟨V,cfg,fun _ => Subset.rfl,by linarith only [hm,Nat.zero_le (g*mass I V)],?_⟩
    exact (Nat.mul_le_mul ((palette hz).trans (Nat.pow_le_pow_left hd _))
      (Nat.pow_le_pow_left hb 2)).trans_eq (by ring)
  obtain ⟨L,hl,h₁,h₂⟩ := block_length (by omega : 0<r) ht (Nat.mul_pos hg hh)
  obtain ⟨U,hu,hv,he,hk⟩ := cfg.blocks hs hz hl
  refine ⟨U,hu,hv,?_,?_⟩
  · have hq : 4*(Z.card/L)*(g*h) ≤ I.card :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.div_le_div_right hd))).trans
        (h₂.trans hr)
    have ht : 4*g*((1+Z.card/L)*(h*P.card)) ≤ I.card*P.card + I.card*P.card := by
      linarith only [Nat.mul_le_mul_right P.card hq,
        Nat.mul_le_mul_right P.card (show 4*(g*h) ≤ I.card by omega)]
    linarith only [hm,Nat.mul_le_mul_left g he,ht]
  calc
    _ ≤ m*L^2*r^2 := Nat.mul_le_mul_right _ (hk.trans (Nat.mul_le_mul_right _ hd))
    _ = m*(L*r)^2 := by ring
    _ ≤ m*(8*m*(g*h))^2 := Nat.mul_le_mul_left m (Nat.pow_le_pow_left h₁ _)
    _ = _ := by ring

end Sample

end Observers

end Directions
