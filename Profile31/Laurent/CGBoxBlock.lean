/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Orders.CGPowerBox

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace PowerBox

/-- Membership in a fixed Laurent group gives a multiplicative box of
cardinality at most `C n^d` and relative boundary at most `1/n`. -/
theorem outer (hq : ∀ i, q i≠0) (hs : ∀ z∈S, Laurent q z.1) :
    ∃ C : ℕ, 0<C ∧ ∀ n : ℕ, 0<n →
      ∃ U : Finset ℂ, 1∈U ∧ (∀ u∈U, u≠0) ∧ U.card≤C*n^d ∧
      ∀ z∈S, n * (U.image (z.1*·) \ U).card ≤ U.card := by
  obtain ⟨ξ,e,M,hM,hrot,he,hlen⟩ := represent hs
  obtain ⟨Y,hy,hY⟩ := seed S ξ hrot
  have hy' : 0<Y.card := card_pos.mpr ⟨_,hy⟩
  refine ⟨M^d*Y.card,by positivity,fun n hn => ?_⟩
  obtain ⟨U,hsub,hcard,hstable,hbox⟩ := power_box hq hY (Nat.mul_pos hM hn) univ
  refine ⟨U,hsub hy,hstable.1,?_,?_⟩
  · rw [card_univ,Fintype.card_fin,mul_pow] at hcard
    exact hcard.trans_eq (by ring)
  let r := U.card/(M*n)
  have ht (i : Fin d) : Near U r (q i*·) := by
    obtain ⟨B,hB⟩ := hbox i (mem_univ _)
    refine ⟨mul_right_injective₀ (hq i), (Nat.le_div_iff_mul_le (Nat.mul_pos hM hn)).mpr ?_⟩
    rw [hB,mul_comm]
    exact Easy.tube_boundary ..
  intro z hz
  have hξ : ξ z≠0 := by
    obtain ⟨m,hm,hh⟩ := hrot z hz
    intro h
    rw [h,zero_pow hm.ne'] at hh
    exact zero_ne_one hh
  have hw := laurent_step hq ht (hstable.2 z hz) hξ (e z) (hlen z hz)
  rw [he z hz]
  apply (Nat.mul_le_mul_left n hw.2).trans
  rw [←mul_assoc,mul_comm n M]
  exact Nat.mul_div_le _ _

theorem block {C : ℕ} (hn : 0<n) (h₁ : 1∈U) (h₀ : ∀ u∈U, u≠0)
    (hc : U.card≤C*n^d)
    (hh : ∀ z∈S, n * (U.image (z.1*·) \ U).card ≤ U.card) :
    ∃ H : Algebraic.Block S n, H.size ≤ C*n^d*n^(S.card*(C*n^d)) := by
  let P := (S ×ˢ U).image (fun p => p.1.2/p.2)
  obtain ⟨B,hb,hsize,hmoves⟩ := Algebraic.additive P hn
  have hinner : ∀ z∈S, ∀ v∈U, n * (B.image (· + ((1:ℂ)*z.2/v)) \ B).card ≤ B.card := by
    intro z hz v hv
    have hm := hmoves (z.2/v) (mem_image.mpr ⟨(z,v),mem_product.mpr ⟨hz,hv⟩,rfl⟩)
    rw [one_mul]
    exact (Nat.mul_le_mul_left _ hm.2).trans (Nat.mul_div_le _ _)
  have hp : P.card≤S.card*(C*n^d) := by
    exact card_image_le.trans ((card_product ..).le.trans (Nat.mul_le_mul_left _ hc))
  exact ⟨⟨U,B,1,one_ne_zero,h₁,hb,h₀,hh,hinner⟩,
    Nat.mul_le_mul hc (hsize.trans (Nat.pow_le_pow_right hn hp))⟩

end PowerBox

end ComplexGap


end Directions.Critical
