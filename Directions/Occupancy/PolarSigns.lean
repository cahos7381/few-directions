module

public import Directions.Occupancy.PolarQuartic

/-!
# A sign decomposition for even order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord

variable {h m : ℕ} {p x y A B s t : ℂ} {S : Finset ℂ}

theorem half_sign (hm : 0 < m) (hx : x ∈ roots (2*m)) :
    x^m = 1 ∨ x^m = -1 := by
  rw [←sq_eq_one_iff,←pow_mul,mul_comm]
  exact (mem_roots (by omega)).mp hx

theorem big_half (f : ℂ → ℂ) (hs : ∀ x ∈ S, f x = 1 ∨ f x = -1) :
    ∃ s : ℂ, s*s = 1 ∧ ∃ T ⊆ S, S.card ≤ 2*T.card ∧ ∀ x ∈ T, f x = s := by
  have hc := card_filter_add_card_filter_not (s := S) (fun x => f x = 1)
  by_cases he : S.card ≤ 2*(S.filter (fun x => f x = 1)).card
  · exact ⟨1,one_mul _,_,filter_subset ..,he,fun _ hx => (mem_filter.mp hx).2⟩
  exact ⟨-1,by norm_num,S.filter (fun x => ¬f x = 1),filter_subset ..,by omega,
    fun x hx => (hs x (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2⟩

theorem block (hm : 0 < m) (p : ℂ) :
    ∃ s t : ℂ, s*s = 1 ∧ t*t = 1 ∧ ∃ S ⊆ hits (2*m) p,
    (hits (2*m) p).card ≤ 4*S.card ∧ ∀ x ∈ S, x^m = s ∧ (partner p x)^m = t := by
  obtain ⟨s,hs,T,hT,hc,hf⟩ := big_half (S := hits (2*m) p) (· ^ m)
    (fun _ hx => half_sign hm (mem_hits.mp hx).1)
  obtain ⟨t,ht,U,hU,hd,hg⟩ := big_half (S := T) (fun x => (partner p x)^m)
    (fun _ hx => half_sign hm (mem_hits.mp (hT hx)).2.1)
  exact ⟨s,t,hs,ht,U,hU.trans hT,by omega,fun x hx => ⟨hf x (hU hx),hg x hx⟩⟩

theorem twice_odd (hm : Odd m) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    (hits (2*m) p).card ≤ 16 := by
  by_contra! he
  have hm' : 0 < m := by obtain ⟨k,hk⟩ := hm;omega
  have hh : 0 < 2*m := by omega
  have hc : (m+2).Coprime (2*m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_add_self_left,Nat.coprime_two_right];exact hm
    rw [Nat.coprime_self_add_left,Nat.coprime_two_left];exact hm
  obtain ⟨A,B,h⟩ := transfer hh ho hc (by omega)
  obtain ⟨s,t,hs,_,S,hS,hc,hf⟩ := block hm' p
  have hn : s ≠ 0 := by intro e;simp [e] at hs
  have hd : S.card ≤ 4 := by
    apply quartic_case (A := A) (B := B) (t := t) hh hp ho hn hS
    intro x hx
    obtain ⟨hs,ht⟩ := hf x hx
    simpa only [pow_add,hs,ht] using h x (hS hx)
  omega

theorem sign_pinned (ht : t*t = 1) (hx : x ≠ 0) (hy : y ≠ 0) (hn : y ≠ -x)
    (hx' : x^m = 1 ∨ x^m = -1) (hy' : y^m = 1 ∨ y^m = -1)
    (hc : Through p x y) (he : t*p + x^(m+1)*y^(m+1)*(t*conj p) = x^(m+1)+y^(m+1))
    (ho : ‖p‖ ≠ 1) : x^m = t ∧ y^m = t := by
  have ht' : t = 1 ∨ t = -1 := sq_eq_one_iff.mp ((sq t).trans ht)
  have h (a : ℂ) (ha : a = 1 ∨ a = -1) : a = t ∨ a = -t := by
    rcases ht' with ht'|ht' <;> rw [ht'] <;> simp [ha,or_comm]
  rw [pow_succ,pow_succ] at he
  rcases h _ hx' with ha|ha <;> rcases h _ hy' with hb|hb
  · exact ⟨ha,hb⟩
  all_goals
    rw [ha,hb] at he
    have ht0 : t ≠ 0 := by intro e;simp [e] at ht
    have hu := congrArg (· * t) ht
    simp only [one_mul] at hu
    unfold Through at hc
  · exfalso
    have e : p = x := by
      apply mul_left_cancel₀ ht0
      linear_combination (t*hc+he+x*y*conj p*hu)/2
    exact hy (by
      apply mul_right_cancel₀ (sub_ne_zero.mpr (off ho))
      rw [←e] at hc
      linear_combination hc)
  · exfalso
    have e : p = y := by
      apply mul_left_cancel₀ ht0
      linear_combination (t*hc+he+x*y*conj p*hu)/2
    exact hx (by
      apply mul_right_cancel₀ (sub_ne_zero.mpr (off ho))
      rw [←e] at hc
      linear_combination hc)
  exfalso
  apply hn
  apply eq_neg_iff_add_eq_zero.mpr
  apply mul_left_cancel₀ ht0
  linear_combination (he-t*hc-x*y*conj p*hu)/2

end Polar

end Directions
