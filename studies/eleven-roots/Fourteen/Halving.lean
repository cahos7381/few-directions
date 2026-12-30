/-
Few Directions Project. Apache-2.0.
Adapted for the standalone proof of the fourteen-point theorem.
-/
module

public import Fourteen.Pole

/-!
# Halving a regular polygon with more than eight endpoints
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Fourteen.Polar

open Chord
variable {h m : ℕ} {p x y A B s t : ℂ} {S : Finset ℂ}

theorem off (hp : ‖p‖ ≠ 1) : p*conj p ≠ 1 := by
  intro e
  have h := congrArg norm e
  rw [norm_mul,norm_conj,norm_one] at h
  apply hp
  nlinarith [norm_nonneg p]

theorem chord_y (hc : Through p x y) : y*(1-x*conj p) = p-x := by
  unfold Through at hc
  linear_combination -hc

theorem quadratic_case (hh : 0 < h) (ho : ‖p‖ ≠ 1) (hs : s ≠ 0)
    (hT : t*t = 1) (hS : S ⊆ hits h p) (hc : 2 < S.card)
    (he : ∀ x ∈ S, A+(s*x)*(t*partner p x)*B = s*x + t*partner p x) :
    s = t ∧ A = t*p ∧ B = t*conj p := by
  let c₂ := s*conj p-s*t*B
  let c₁ := -A*conj p-s+s*t*B*p+t
  let c₀ := A-t*p
  have h (x) (hx : x ∈ S) : c₂*x^2+c₁*x+c₀ = 0 := by
    unfold c₂ c₁ c₀
    linear_combination (1-x*conj p)*(he x hx) -
      (s*t*B*x-t)*chord_y (hit_chord hh ho (hS hx))
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hc
  obtain ⟨h₂,h₁,h₀⟩ := Grid.quadratic_vanish hxy hxz hyz (h x hx) (h y hy) (h z hz)
  unfold c₂ at h₂
  unfold c₁ at h₁
  unfold c₀ at h₀
  have hb : conj p = t*B := by
    apply mul_left_cancel₀ hs
    linear_combination h₂
  refine ⟨?_,sub_eq_zero.mp h₀,by rw [hb,←mul_assoc,hT,one_mul]⟩
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (s-t)*(p*conj p-1) = 0 from ?_)).resolve_right
    (sub_ne_zero.mpr (off ho))
  linear_combination h₁ + p*h₂ + conj p*h₀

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

theorem same_coset (hm : 0 < m) (he : Even m) (ho : ‖p‖ ≠ 1)
    (hs : 8 < (hits (2*m) p).card) :
    ∃ t : ℂ, ∀ x ∈ hits (2*m) p, x^m = t ∧ (partner p x)^m = t := by
  have hh : 0 < 2*m := by omega
  have hc : (m+1).Coprime (2*m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_two_right,Nat.odd_iff]
      rw [Nat.even_iff] at he
      omega
    rw [Nat.coprime_self_add_left];exact Nat.coprime_one_left _
  obtain ⟨A,B,H⟩ := transformed_ray hh hc p
  have h (x) (hx : x ∈ hits (2*m) p) :=
    ray_iff.mp (H _ (mem_hits.mp hx).1 _ (mem_hits.mp hx).2.1 (hit_chord hh ho hx))
  obtain ⟨s,t,h₁,h₂,S,hS,hl,hf⟩ := block hm p
  have hn : s ≠ 0 := by intro e;simp [e] at h₁
  obtain ⟨_,rfl,rfl⟩ := quadratic_case (A := A) (B := B) hh ho hn h₂ hS (by omega)
    (fun x hx => by simpa only [pow_succ,(hf x hx).1,(hf x hx).2] using h x (hS hx))
  refine ⟨t,?_⟩
  intro x hx
  obtain ⟨hr,hu,hv⟩ := mem_hits.mp hx
  exact sign_pinned h₂ (unit_ne (roots_unit hh hr)) (unit_ne (roots_unit hh hu)) hv
    (half_sign hm hr) (half_sign hm hu) (hit_chord hh ho hx) (h x hx) ho

theorem odd_bound (he : Odd h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) : (hits h p).card ≤ 4 :=
  (hit_sample (by obtain ⟨k,hk⟩ := he; omega) hp ho).odd he

end Fourteen.Polar
