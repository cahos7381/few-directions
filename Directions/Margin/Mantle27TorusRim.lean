module

public import Directions.Margin.Mantle27TorusCross

/-!
# The union of two quarter-turned odd polygons contributes at most 28
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Frame

variable {A : Frame} {S T : Finset (ℂ × ℂ)} {h : ℕ}

theorem twin_single_layer (hr : A.r = 0) (hp : A.R = twin)
    (hh : 0 < h) (ho : Odd h)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2)
    (hx : ∀ p ∈ S, p.1^h = 1)
    {t : ℂ} (ht : t ≠ 0) (hy : ∀ p ∈ S, p.2^h = t) : S.card ≤ 12 := by
  rcases S.eq_empty_or_nonempty with h|⟨q,hq⟩
  · simp [h]
  have hy' (p) (hp : p ∈ S) : p.2 ≠ 0 := by
    intro hz
    have h := hy p hp
    rw [hz,zero_pow hh.ne'] at h
    exact ht h.symm
  have hs : Scaled S Prod.fst Prod.snd h 1 q.2⁻¹ := by
    intro p hp
    rw [one_mul,Directions.mem_roots hh,Directions.mem_roots hh,hx p hp,
      mul_pow,inv_pow,hy q hq,hy p hp,inv_mul_cancel₀ ht]
    exact ⟨rfl,rfl⟩
  simpa using twin_odd hr hp he hy' hh ho one_ne_zero (inv_ne_zero (hy' q hq)) hs

theorem twin_two_layers (hr : A.r = 0) (hp : A.R = twin)
    (hh : 0 < h) (ho : Odd h)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2)
    (hx : ∀ p ∈ S, p.1^h = 1) (hy : ∀ p ∈ S, Sign (p.2^h)) : S.card ≤ 24 := by
  let R (p : ℂ × ℂ) := p.2^h = 1
  have h₁ : (S.filter R).card ≤ 12 :=
    twin_single_layer hr hp hh ho (fun p h => he p (mem_filter.mp h).1)
      (fun p h => hx p (mem_filter.mp h).1) one_ne_zero (fun _ h => (mem_filter.mp h).2)
  have h₂ : (S.filter (fun p => ¬R p)).card ≤ 12 :=
    twin_single_layer hr hp hh ho (fun p h => he p (mem_filter.mp h).1)
      (fun p h => hx p (mem_filter.mp h).1) (by norm_num : (-1:ℂ) ≠ 0)
      (fun p h => (hy p (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2)
  rw [← card_filter_add_card_filter_not (s:=S) R]
  omega

theorem rim_count (hr : A.r = 0) (hp : A.R = twin)
    (hh : 0 < h) (ho : Odd h)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2)
    {z : ℂ} (hz : z^2 = -1)
    (hs : ∀ p ∈ S, p.1^h = 1 ∧ Sign (p.2^h) ∨ (p.1^h)^2 = -1 ∧ p.2^h = z) :
    S.card ≤ 28 := by
  let R (p : ℂ × ℂ) := p.1^h = 1 ∧ Sign (p.2^h)
  let T := S.filter R
  let U := S.filter (fun p => ¬ R p)
  have ht (p) (ht' : p ∈ T) : p.1^h = 1 ∧ Sign (p.2^h) := (mem_filter.mp ht').2
  have hu (p) (hh : p ∈ U) : (p.1^h)^2 = -1 ∧ p.2^h = z :=
    (hs p (mem_filter.mp hh).1).resolve_left (mem_filter.mp hh).2
  have he₁ (p) (h : p ∈ T) := he p (mem_filter.mp h).1
  have he₂ (p) (h : p ∈ U) := he p (mem_filter.mp h).1
  have hp₁ (p) (hh : p ∈ T) : p.1^(2*h) = 1 ∧ p.2^(2*h) = 1 := by
    rw [mul_comm 2 h,pow_mul,pow_mul,(ht p hh).1,one_pow,sq_sign (ht p hh).2]
    exact ⟨rfl,rfl⟩
  have hp₂ (p) (hh : p ∈ U) : p.1^(2*h) = -1 ∧ p.2^(2*h) = -1 := by
    rw [mul_comm 2 h,pow_mul,pow_mul,(hu p hh).1,(hu p hh).2,hz]
    exact ⟨rfl,rfl⟩
  have hc := twin_two_layers hr hp hh ho he₁ (fun p h => (ht p h).1) (fun p h => (ht p h).2)
  obtain ⟨hd,hg⟩ := signed_cross hr hp hh he₁ he₂ hp₁ hp₂
  have hcard : T.card + U.card = S.card := card_filter_add_card_filter_not R
  have hn : z ≠ 0 := by intro ht; norm_num [ht] at hz
  by_cases hbig : 8 < T.card
  · have hy (p) (hh' : p ∈ U) : p.2 ≠ 0 := by
      intro he'
      exact hn (by rw [← (hu p hh').2,he',zero_pow hh.ne'])
    have hny (p) (hh' : p ∈ U) (q) (hq : q ∈ U) : p.2 ≠ -q.2 := by
      intro he'
      have he'' := (hu p hh').2
      rw [he',ho.neg_pow,(hu q hq).2] at he''
      exact hn (neg_eq_self.mp he'')
    have := opposite_bound hr hp he₂ (hg hbig) hy hny
    omega
  omega

end Frame

theorem torsion_rim_28 {S : Finset (ℂ × ℂ)} {h : ℕ} {d e f D : ℂ}
    (hh : 0 < h) (ho : Odd h) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hs : ∀ p ∈ S, p.1^h = 1 ∧ (p.2^h = 1 ∨ p.2^h = -1) ∨
      (p.1^h)^2 = -1 ∧ p.2^h = Complex.I^h)
    (hPQ : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 28 := by
  have hm : (-1:ℂ) ≠ 0 := by norm_num
  have hne : (2:ℂ) ≠ 0 ∨ e ≠ 0 := .inl (by norm_num)
  obtain ⟨A,hr,hp,_,_,_,heq⟩ := rectangle_data hm hm hd hf hD hne
  have hz : (Complex.I^h)^2 = -1 := by rw [pow_right_comm,Complex.I_sq,ho.neg_one_pow]
  exact Frame.rim_count hr hp hh ho (fun p hp => (heq _ _).mpr (hPQ p hp)) hz hs

end Directions.Biquad
