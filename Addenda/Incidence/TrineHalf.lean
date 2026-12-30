module

public import Addenda.Incidence.TrineSeat

/-!
# At least half the triples have the required square root
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine

open Atoms Frequency Tangencies Generic
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' : ℂ}

open Triple

def viable (h : ℕ) := (powersetCard 3 (roots h)).filter (square h)

theorem shifted_square (hh : 0 < k) (hx : Y ∈ powersetCard 3 (roots (2*k)))
    (hn : ¬square (2*k) Y) :
    rotate (Apex.edge (2*k)) Y ∈ viable (2*k) := by
  have hp : 0 < 2*k := by omega
  have hv : Even (2*k) := even_two_mul _
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hx
  have hr := Apex.edge_root hp
  have hm := (mem_roots hp).mpr hr.pow_eq_one
  have ha := unit_ne (roots_unit hp hm)
  have he := half_axis hh (Moving.neg_root hp hv (products hp hs)) (fun w hw h => hn ⟨w,hw,h⟩)
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨image_subset_iff.mpr
    (fun x hx => mul_mem_roots hp hm (hs hx)),by rw [rot_n ha,hc]⟩,square_root hh ?_⟩
  have hi : Set.InjOn (Apex.edge (2*k)*·) ↑Y := fun _ _ _ _ e => mul_left_cancel₀ ha e
  have hz : productOf (rotate (Apex.edge (2*k)) Y) =
      Apex.edge (2*k)^3 * productOf Y := by
    rw [productOf,productOf,rotate,prod_image hi,prod_mul_distrib,prod_const,hc]
  rw [hz,←mul_neg,mul_pow,he,←pow_mul,mul_comm 3,pow_mul,Phase.half_neg hr hh]
  norm_num

theorem half (hh : 0 < h) (hv : Even h) : h.choose 3 ≤ 2*(viable h).card := by
  obtain ⟨k,rfl⟩ := even_iff_two_dvd.mp hv
  let A := powersetCard 3 (roots (2*k))
  have hb : viable (2*k) ⊆ A := filter_subset ..
  have hq : (A \ viable (2*k)).card ≤ (viable (2*k)).card := by
    have hn := (Apex.edge_root hh).ne_zero hh.ne'
    apply card_le_card_of_injOn (rotate (Apex.edge (2*k))) _
      (Function.LeftInverse.injective (rot_inv hn)).injOn
    intro Y hy
    obtain ⟨hy,he⟩ := mem_sdiff.mp hy
    exact shifted_square (by omega) hy (fun h => he (mem_filter.mpr ⟨hy,h⟩))
  rw [card_sdiff_of_subset hb,show A.card=(2*k).choose 3 by dsimp [A];rw [card_powersetCard,card_roots hh]] at hq
  omega

end Trine

end Trace

end Directions
