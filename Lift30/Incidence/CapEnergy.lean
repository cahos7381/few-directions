/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapDifference
public import Lift30.Incidence.CapMoments

/-!
# Distinct normalized displacements in bounded line multiplicity
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Dilations

namespace LineBound

variable {P S X : Finset ℂ} {s : ℂ → ℝ} {p q x y u v : ℂ}
    {n r c m N K B : ℕ} {f : ℝ × ℂ} {i j l : ℂ × ℂ} {G : Finset (ℝ × ℂ)}
variable {C : ℕ}

theorem scale_sum (h : N^2 ≤ r^2*(N*m+r^2*(r*m*B))) (hm : m ≤ r) :
    N^2 ≤ 4*(B+1)*r^5*m := by
  by_cases hl : N ≤ 2*m*r^2
  · linarith only [Nat.pow_le_pow_left hl 2,Nat.mul_le_mul_left (4*r^4*m) hm,
      Nat.zero_le (B*r^5*m)]
  linarith only [h,Nat.mul_le_mul_left N (le_of_not_ge hl),Nat.zero_le (B*r^5*m),
      Nat.zero_le (r^5*m)]

theorem mult_bound (hp : LineBound S B) (hv : Valid s S) (hb : Bounded s S m) (hm : m ≤ S.card) :
    (mult S s)^2 ≤ 4*(B+1)*S.card^5*m := by
  have hh := graph_bound (B:=B) (D:=S ×ˢ S) (E:=links S s) (label:=fun i => s i.2)
    (fun i _ => filter_subset ..) (fun _ hi => label_bound hv hb hi) (product_bound hv hb)
    (fun _ hi _ hj => (relation hv hi hj).1) (fun y _ z _ hn => by
      convert codegree hp hv hn using 1
      congr 2)
  rw [card_product,←sq] at hh
  exact (Nat.pow_le_pow_left (links_total _ _) 2).trans (scale_sum hh hm)

theorem light (hp : LineBound P B) (hs : S ⊆ P) (hv : Valid s S)
    (hb : Bounded s S m) (hm : 0<m) : (work P S s)^4 ≤ 64*(B+1)^3*S.card^5*P.card^6*m := by
  have hb' : Bounded s S (min m S.card) :=
    fun t => le_min (hb t) (card_filter_le ..)
  have ht := mult_bound (hp.mono hs) hv hb' (min_le_right ..)
  have hx : (mult S s)^2 ≤ 4*(B+1)*S.card^5*m := ht.trans (Nat.mul_le_mul_left _ (min_le_left ..))
  have he := (work_estimate hp hv).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ B)))
  by_cases hl : work P S s ≤ 2*S.card^2
  · have hn : S.card^3 ≤ P.card^6 := by
      rcases Nat.eq_zero_or_pos P.card with hn|hn
      · have h : S.card=0 := by have := card_le_card hs;omega
        simp [h]
      exact (Nat.pow_le_pow_left (card_le_card hs) _).trans (Nat.pow_le_pow_right hn (by decide))
    apply le_trans (b:=64*S.card^5*P.card^6*m)
    · linarith only [Nat.pow_le_pow_left hl 4,Nat.mul_le_mul_left (S.card^5) hn,
      Nat.le_mul_of_pos_right (S.card^5*P.card^6) hm,Nat.zero_le (S.card^5*P.card^6)]
    rw [show 64*(B+1)^3*S.card^5*P.card^6*m=64*S.card^5*P.card^6*m*(B+1)^3 by ring]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hl' : work P S s ≤ 2*(work P S s - S.card^2) := by omega
  have h : (work P S s)^4 ≤ (2*(work P S s - S.card^2))^4 := Nat.pow_le_pow_left hl' _
  linarith only [h,Nat.pow_le_pow_left he 2,Nat.mul_le_mul_right (((B+1)*P.card^3)^2) hx]

theorem balance {e d : ℕ} (hp : 0<c)
    (hm : m=4*r*N/c) (hd : d*(m+1) ≤ r*N) (hs : c ≤ 2*(e+d))
    (he : e^4 ≤ 64*(B+1)^3*r^5*n^6*m) : c^5 ≤ 65536*(B+1)^3*r^6*n^6*N := by
  have h₁ : 4*r*N < (m+1)*c := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  have h₂ : m*c ≤ 4*r*N := by rw [hm];exact Nat.div_mul_le_self ..
  have h₃ : 4*d ≤ c := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<m+1 by omega)
    linarith only [h₁,hd]
  have hl : c ≤ 4*e := by omega
  linarith only [Nat.mul_le_mul_right c (Nat.pow_le_pow_left hl 4),Nat.mul_le_mul_right c he,
    Nat.mul_le_mul_left ((B+1)^3*r^5*n^6) h₂]

theorem mixed_bound (hp : LineBound P B) (hs : S ⊆ P) (hv : Valid s S) :
    (work P S s)^5 ≤ 65536*(B+1)^3*S.card^6*P.card^6*additive P := by
  rcases Nat.eq_zero_or_pos (work P S s) with hc|hc
  · rw [hc,zero_pow (by decide)]
    omega
  have ha : work P S s ≤ S.card*additive P :=
    (heavy hs hv).trans (Nat.mul_le_mul_right _ card_image_le)
  let m := 4*S.card*additive P/work P S s
  have hm : 0<m := Nat.div_pos (by linarith only [ha,Nat.zero_le (S.card * additive P)]) hc
  apply balance (B:=B) (n:=P.card) (r:=S.card) (m:=m) hc rfl _ (split_work P S s m)
  · apply le_trans (light hp ((filter_subset ..).trans hs) (fun _ h => hv _ (mem_filter.mp h).1)
      (rare_bound S s m) hm)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_filter_le ..) _)))
  exact (Nat.mul_le_mul_right _ (heavy ((show common S s m ⊆ S from filter_subset ..).trans hs)
    (fun _ h => hv _ (mem_filter.mp h).1))).trans
      (by rw [mul_right_comm];exact Nat.mul_le_mul_right _ (common_size ..))

theorem energy_bound (hp : LineBound P B) (hv : Valid s P) :
    (work P P s)^5 ≤ 65536*(B+1)^3*P.card^12*additive P := by
  exact (mixed_bound hp (Subset.refl _) hv).trans_eq (by ring)

theorem subset_expansion {A : Finset (ℂ × ℂ)} (hp : LineBound P B) (hv : Valid s P)
    (hs : A ⊆ P ×ˢ P) :
    A.card^10 ≤ 65536*(B+1)^3*P.card^12*additive P*(A.image (view s)).card^5 := by
  have ht := (image_bound A (view s)).trans (Nat.mul_le_mul_left _ (energy_sub hs _))
  calc
    _ = (A.card^2)^5 := by ring
    _ ≤ _ := Nat.pow_le_pow_left ht 5
    _ = (work P P s)^5*(A.image (view s)).card^5 := by rw [mul_pow,mul_comm];rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (energy_bound hp hv)

theorem distinct_vectors {s : ℂ → ℝ} {E : Finset (ℂ × ℂ)} (hp : LineBound P B)
    (hs : Valid s P) (he : E ⊆ P ×ˢ P) (hm : P.card^2 ≤ K*E.card)
    (hn : limit B (65536*(B+1)^3*K^10*C^5) < P.card) :
    C*P.card < (E.image (view s)).card := by
  have ht := energy_decay hp hn
  have h₀ := (Nat.zero_le _).trans_lt hn
  by_contra! h
  have hu := subset_expansion hp hs he
  have hv := Nat.mul_le_mul_left (65536*(B+1)^3*P.card^12*additive P) (Nat.pow_le_pow_left h 5)
  linarith only [Nat.mul_le_mul_left (K^10) (hu.trans hv),
    Nat.pow_le_pow_left hm 10,Nat.mul_lt_mul_of_pos_left ht (pow_pos h₀ 17)]

end LineBound

end Directions.BandGap.Lift


