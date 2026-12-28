module

public import Directions.NearMinimum.ObservationScale

/-!
# The energy alternative for a linear number of triangles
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

theorem compact (hs : Stabbing I T P h) (hz : Uses I T V Z)
    (hm : I.card*P.card ≤ g*mass I V) (hh : 0<h) (hg : 0<g)
    (hd : Z.card ≤ m) (hn : P.card ≤ m) (hr : P.card ≤ B*I.card) (hb : 0<B) :
    ∃ U, Sample P I T U ∧ (∀ i, U i ⊆ V i) ∧ I.card*P.card ≤ 2*g*mass I U ∧
      (observations I T U).card*P.card^2 ≤ 64*B^2*g^2*m^3*h^2 := by
  obtain ⟨U,hu,hv,he,hk⟩ := cfg.compress hs hz hm hh hg hd (min_le_left I.card m)
    (min_le_right ..)
  refine ⟨U,hu,hv,he,?_⟩
  have ht : P.card ≤ B*min I.card m := by
    rw [←Nat.mul_min_mul_left]
    exact le_min hr (hn.trans (Nat.le_mul_of_pos_left m hb))
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)).trans
  linarith only [Nat.mul_le_mul_left (B^2) hk]

theorem at_density (hc : Sparse P c) (hm : I.card*P.card ≤ g*mass I V)
    (hr : P.card ≤ B*I.card) (hn : 0<P.card) :
    P.card^2 ≤ 2*g^2*(observations I T V).card*c ∨
    P.card^8 ≤ 2^21*B^4*g^10*(observations I T V).card^5*additive P := by
  have hp : 0<I.card := Nat.pos_of_mul_pos_left (hn.trans_le hr)
  rcases cfg.dense hc hm hp hn with h|h
  · exact Or.inl h
  right
  have hk : I.card^4*P.card^4 ≤ 2^21*g^10*(observations I T V).card^5*additive P := by
    apply Nat.le_of_mul_le_mul_left _ hp
    exact (show I.card*(I.card^4*P.card^4) = I.card^5*P.card^4 by ring).le.trans
      (h.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (min_le_left ..))).trans_eq
        (by ring)))
  linarith only [Nat.mul_le_mul_right (P.card^4) (Nat.pow_le_pow_left hr 4),
    Nat.mul_le_mul_left (B^4) hk]

theorem threshold (hc : Sparse P c) (hs : Stabbing I T P h) (hz : Uses I T V Z)
    (hm : I.card*P.card ≤ g*mass I V) (hh : 0<h) (hg : 0<g)
    (hd : Z.card ≤ m) (ht : P.card ≤ m) (hr : P.card ≤ B*I.card) (hn : 0<P.card) :
    P.card^4 ≤ 512*B^2*g^4*m^3*h^2*c ∨
    P.card^18 ≤ 2^61*B^14*g^20*m^15*h^10*additive P := by
  obtain ⟨U,hu,_,he,hk⟩ := cfg.compact hs hz hm hh hg hd ht hr (Nat.pos_of_mul_pos_right
    (hn.trans_le hr))
  rcases hu.at_density hc he hr hn with h|h
  · left
    linarith only [Nat.mul_le_mul_right (P.card^2) h,Nat.mul_le_mul_right (g^2*c) hk]
  right
  linarith only [Nat.mul_le_mul_right (P.card^10) h,Nat.mul_le_mul_right
    (B^4*g^10*additive P) (Nat.pow_le_pow_left hk 5)]

end Sample

end Observers

end Directions
