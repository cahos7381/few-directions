module

public import Directions.NearMinimum.DilationCodegree

/-!
# A fourth-power estimate for the less frequent scales
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Dilations

open Corners Grid Views
open scoped Classical

variable {P S O X Y A B U V : Finset ℂ} {s : ℂ → ℝ} {p q x y u v z w a b : ℂ}
    {n r k c m L N K M T H W R : ℕ} {f : ℝ × ℂ} {i j l : ℂ × ℂ} {t α β : ℝ}
    {G : Finset (ℝ × ℂ)}

theorem scale_sum (h : N^2 ≤ r^2*(N*m+r^2*(r*m*2))) (hm : m ≤ r) :
    N^2 ≤ 4*r^5*m := by
  by_cases hl : N ≤ 2*m*r^2
  · linarith only [Nat.pow_le_pow_left hl 2,Nat.mul_le_mul_left (4*r^4*m) hm]
  linarith only [h,Nat.mul_le_mul_left N (le_of_not_ge hl)]

theorem mult_bound (hp : General S) (hv : Valid s S) (hb : Bounded s S m) (hm : m ≤ S.card) :
    (mult S s)^2 ≤ 4*S.card^5*m := by
  have hh := graph_bound (D:=S ×ˢ S) (E:=links S s) (label:=fun i => s i.2)
    (fun i _ => filter_subset ..) (fun _ hi => label_bound hv hb hi) (product_bound hv hb)
    (fun _ hi _ hj => (relation hv hi hj).1) (fun y _ z _ hn => by
      convert codegree hp hv hn using 1
      congr 2)
  rw [card_product,←sq] at hh
  exact (Nat.pow_le_pow_left (links_total _ _) 2).trans (scale_sum hh hm)

theorem light (hp : General P) (hs : S ⊆ P) (hv : Valid s S)
    (hb : Bounded s S m) (hm : 0<m) : (work P S s)^4 ≤ 64*S.card^5*P.card^6*m := by
  have hb' : Bounded s S (min m S.card) :=
    fun t => le_min (hb t) (card_filter_le ..)
  have ht := mult_bound (hp.mono hs) hv hb' (min_le_right ..)
  have hx : (mult S s)^2 ≤ 4*S.card^5*m := ht.trans (Nat.mul_le_mul_left _ (min_le_left ..))
  have he := work_estimate hp hv
  by_cases hl : work P S s ≤ 2*S.card^2
  · have hn : S.card^3 ≤ P.card^6 := by
      rcases Nat.eq_zero_or_pos P.card with hn|hn
      · have h : S.card=0 := by have := card_le_card hs;omega
        simp [h]
      exact (Nat.pow_le_pow_left (card_le_card hs) _).trans (Nat.pow_le_pow_right hn (by decide))
    linarith only [Nat.pow_le_pow_left hl 4,Nat.mul_le_mul_left (S.card^5) hn,
      Nat.le_mul_of_pos_right (S.card^5*P.card^6) hm,Nat.zero_le (S.card^5*P.card^6)]
  have hl' : work P S s ≤ 2*(work P S s - S.card^2) := by omega
  have h : (work P S s)^4 ≤ (2*(work P S s - S.card^2))^4 := Nat.pow_le_pow_left hl' _
  linarith only [h,Nat.pow_le_pow_left he 2,Nat.mul_le_mul_right (P.card^6) hx]

end Dilations

end Directions
