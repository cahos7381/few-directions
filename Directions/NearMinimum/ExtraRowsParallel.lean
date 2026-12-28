module

public import Directions.NearMinimum.CompleteObs

/-!
# No side-direction class occupies a positive fraction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

theorem data_mono (hj : J ⊆ I) (P : Finset ℂ) (T : ℕ → Tri) :
    data P J T ⊆ data P I T := by
  intro w hw
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hw
  exact mem_biUnion.mpr ⟨i,hj hi,h⟩

namespace Config
variable (cfg : Config P I T)
include cfg

theorem parallel (hn : 6 ≤ P.card) (hc : (colors P I T).card ≤ D*P.card)
    (he : Progressions.limit (2^30*D^5) < P.card) (w : Observers.Key) :
    2*(group I T w).card < P.card := by
  by_contra! hl
  let J := group I T w
  have hj : J ⊆ I := filter_subset ..
  obtain ⟨h,hm⟩ := all_observers cfg.gen (cfg.restrict hj).proper (cfg.restrict hj).unique hn
  have hs := h.single_class (k:=w) (fun _ hi => (mem_filter.mp hi).2)
  rw [←size] at hc
  have hk : (observations J T (available P T)).card ≤ D*P.card :=
    (card_le_card (data_mono hj P T)).trans hc
  have ht := total_sq J T (available P T)
  have h₀ : 0<P.card := by omega
  have hu : 0<J.card := Nat.pos_of_mul_pos_left (h₀.trans_le hl)
  have h₁ : (J.card*P.card)^10 ≤
      2^10*(D*P.card)^5*(65536*J.card^6*P.card^6*Dilations.additive P) := by
    apply (Nat.pow_le_pow_left hm 10).trans
    rw [mul_pow,show (mass J (available P T))^10 = ((mass J (available P T))^2)^5 by ring,
      mul_assoc]
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left ht 5).trans
      (by rw [mul_pow];exact Nat.mul_le_mul (Nat.pow_le_pow_left hk 5) hs)
  have h₂ : J.card^4 ≤ 2^26*D^5*P.card*Dilations.additive P := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < J.card^6*P.card^10 by positivity)
    linarith only [h₁]
  change P.card ≤ 2*J.card at hl
  linarith only [h₂,Nat.pow_le_pow_left hl 4,
    Nat.mul_lt_mul_of_pos_left (Progressions.energy_decay cfg.gen he) h₀]

end Config

end CompleteViews

end Directions
