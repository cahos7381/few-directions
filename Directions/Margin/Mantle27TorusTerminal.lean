module

public import Directions.Margin.Mantle27TorusDominant

/-!
# Retaining the quarter turns until the last halving
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad
variable (Q : Quad) {S : Finset (ℂ × ℂ)} {m h : ℕ} {v : ℂ}

def Strong (S : Finset (ℂ × ℂ)) : Prop :=
  ∀ p ∈ S, ∀ s : ℂ, Sign s → ¬ Q.Holds (s*p.1) (-p.2)

def ordinary (S : Finset (ℂ × ℂ)) := S.filter (fun p => p.1^2 ≠ -1)

theorem step (hm : 0 < m) (hm' : Even m) (hv : v ≠ 0)
    (hs : Scaled S Prod.fst Prod.snd (2*m) 1 v)
    (he : ∀ p ∈ S, Q.Holds p.1 p.2)
    (hstrong : Q.Strong S) (hc : 24 < S.card)
    (hy : ∀ p ∈ S, p.2⁻¹ ∈ O) :
    ∃ w : ℂ, w ≠ 0 ∧ w ∈ O ∧ ∀ p ∈ S, w*p.2 ∈ Directions.roots m ∧
      (p.1^m=1 ∨ (p.1^m = -1 ∧ p.1^2 = -1)) := by
  obtain ⟨t,ht,h⟩ := Q.anchor_reduce hm hm' hv hs he hc
  have hx (p) (hp : p ∈ S) : p.1 ∈ Directions.roots (2*m) := by
    simpa only [one_mul] using (hs p hp).1
  have hs' (p) (hp : p ∈ S) : (v*p.2)^m = t := by
    have hr := h p hp
    have hu := Polar.half_sign hm (hs p hp).2
    rcases ht with rfl|rfl <;> rcases hu with hu|hu
    · exact hu
    · exact False.elim (hstrong p hp _ (Polar.half_sign hm (hx p hp)) (by simpa [hu] using hr))
    · exact False.elim (hstrong p hp _ (Polar.half_sign hm (hx p hp)) (by simpa [hu] using hr))
    exact hu
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < S.card by omega)
  have hq' := right_ne_zero_of_mul (unit_ne (roots_unit (by omega) (hs q hq).2))
  refine ⟨q.2⁻¹,inv_ne_zero hq',hy q hq,?_⟩
  intro p hp
  constructor
  · rw [Directions.mem_roots hm,show q.2⁻¹*p.2 = (v*q.2)⁻¹*(v*p.2) by field_simp,
      mul_pow,inv_pow,hs' q hq,hs' p hp,inv_mul_cancel₀ ht.ne]
  rcases Polar.half_sign hm (hx p hp) with hs''|hs''
  · exact .inl hs''
  have hr := h p hp
  rw [hs'',hs' p hp,← sq,Frame.sq_sign ht,one_mul] at hr
  have hx' := unit_ne (roots_unit (by omega) (hx p hp))
  have hy' := right_ne_zero_of_mul (unit_ne (roots_unit (by omega) (hs p hp).2))
  rw [neg_one_mul] at hr
  have hm'' : (-1:ℂ) ≠ 0 := by norm_num
  have ht' := flip_axis hm'' hm'' hx' hy' ((Q.rect hx').mp (he p hp))
    ((Q.rect (neg_ne_zero.mpr hx')).mp hr)
  exact .inr ⟨hs'',by simpa using ht'⟩

theorem terminal (hh : 0 < h) (hv : v ≠ 0) (hu : v ∈ O)
    (hs : Scaled S Prod.fst Prod.snd h 1 v)
    (he : ∀ p ∈ S, Q.Holds p.1 p.2)
    (hstrong : Q.Strong S) (hc : 24 < S.card)
    (hy : ∀ p ∈ S, p.2⁻¹ ∈ O) :
    ∃ m : ℕ, Odd m ∧ ∃ w : ℂ, w ≠ 0 ∧ w ∈ O ∧
      Scaled (ordinary S) Prod.fst Prod.snd (2*m) 1 w := by
  induction h using Nat.strong_induction_on generalizing v with
  | ind h ih =>
    rcases Nat.even_or_odd h with ho|ho
    swap
    · refine ⟨h,ho,v,hv,hu,?_⟩
      intro p hp
      obtain ⟨hx,hy⟩ := hs p (mem_filter.mp hp).1
      rw [Directions.mem_roots (by omega),Directions.mem_roots (by omega),mul_comm 2 h,
        pow_mul,pow_mul,(Directions.mem_roots hh).mp hx,(Directions.mem_roots hh).mp hy,
        one_pow]
      exact ⟨rfl,rfl⟩
    obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp ho
    rcases Nat.even_or_odd m with hm|hm
    swap
    · exact ⟨m,hm,v,hv,hu,fun p hp => hs p (mem_filter.mp hp).1⟩
    obtain ⟨w,hw,hw',hw''⟩ := Q.step (by omega) hm hv hs he hstrong hc hy
    obtain ⟨n,rfl⟩ := even_iff_two_dvd.mp hm
    rcases Nat.even_or_odd n with hn|hn
    · apply ih (2*n) (by omega) (by omega) hw hw'
      intro p hp
      obtain ⟨hy',hx'⟩ := hw'' p hp
      refine ⟨?_,hy'⟩
      rw [one_mul,Directions.mem_roots (by omega)]
      rcases hx' with h|⟨_,h⟩
      · exact h
      rw [pow_mul,h,hn.neg_one_pow]
    refine ⟨n,hn,w,hw,hw',?_⟩
    intro p hp
    obtain ⟨hp',hne⟩ := mem_filter.mp hp
    obtain ⟨hy',hx'⟩ := hw'' p hp'
    rw [one_mul]
    exact ⟨(Directions.mem_roots (by omega)).mpr
      (hx'.resolve_right (fun h => hne h.2)),hy'⟩

end Dyadic.Quad

end Directions.Biquad
