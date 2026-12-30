module

public import Lift30.Background.Orders.SightColumn

/-!
# Two bounds for the number of rational directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

theorem per_direction (P : Finset ℂ) :
    ∑ d∈rationalCodes P, (P.filter (fun z => d∈serves P z)).card ≤ countPairs P := by
  let D := rationalCodes P
  let A := fun z => D.filter (fun d => d∈serves P z)
  have hc : ∑ d∈D, (P.filter (fun z => d∈serves P z)).card = ∑ z∈P, (A z).card :=
    by
      let B := fun d => P.filter (fun z => d∈serves P z)
      refine (Incidence.count_both D P B (fun _ _ => filter_subset ..)).trans ?_
      refine sum_congr rfl fun z hz => congrArg card ?_
      ext d
      simp only [A,B,mem_filter,hz,true_and]
  rw [hc]
  refine sum_le_sum (fun z _ => ?_)
  refine le_trans (card_le_card (show A z ⊆ (P.filter (fun x => rational (x-z))).image (fan z)
    from ?_)) card_image_le
  intro d hd
  obtain ⟨hv,hp⟩ := mem_filter.mp hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact mem_image_of_mem _ (mem_filter.mpr ⟨(mem_erase.mp hx).2,
    rational_iff.mpr (mem_filter.mp hv).2⟩)

theorem columns (hg : General P) :
    (rationalCodes P).card*(P.card-2*slack P) ≤ countPairs P := by
  have hx := sum_le_sum (s:=rationalCodes P)
    (fun d hd => served hg (mem_filter.mp hd).1)
  rw [sum_const,smul_eq_mul] at hx
  exact hx.trans (per_direction P)

theorem amplification (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (he : P.card^5*constant <
      (max (P.card*((rationalCodes P).card-slack P))
        ((rationalCodes P).card*(P.card-2*slack P)))^3) :
    orient P :=
  jump hg hn hm (he.trans_le (Nat.pow_le_pow_left (max_le (rays hg) (columns hg)) 3))

theorem away (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (hk : (k*l)^3*constant < P.card) (hr : P.card ≤ k*(rationalCodes P).card)
    (hs : P.card ≤ l*(P.card-2*slack P)) : orient P := by
  apply density hg hn hm hk
  rw [sq]
  refine (Nat.mul_le_mul hr hs).trans ((le_of_eq ?_).trans
    (Nat.mul_le_mul_left _ (columns hg)))
  ring

end Sight

end Directions
