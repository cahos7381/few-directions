module

public import Directions.Margin.Mantle27TorusTwice

/-!
# A thirty-two point bound after removing sign coincidences
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Anchor
variable {T : Finset (ℂ × ℂ)} {F : Fibre} {h m : ℕ} {v d e f D : ℂ}

theorem halve32 (hm : 0 < m) (he : Even m)
    (a : Scaled T Prod.fst Prod.snd (2*m) 1 v) (hv : v ≠ 0)
    (g : Steps T F) (f : Free T Prod.fst Prod.snd F.Holds)
    (hc : 32 < T.card) :
    ∃ v' : ℂ, v' ≠ 0 ∧ Scaled T Prod.fst Prod.snd m 1 v' := by
  have hcop : (m+1).Coprime (2*m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_two_right,Nat.odd_iff]
      rw [Nat.even_iff] at he
      omega
    rw [Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  obtain ⟨G,hG,h⟩ := g (by omega) hcop hv a
  obtain ⟨s,t,hs,ht,S,hS,hb,hst⟩ := a.part hm
  simp only [one_mul] at hst
  obtain ⟨hs₁,hr⟩ := hG.linear s (t*v) hs (mul_ne_zero ht.ne hv) S hS
    (by omega) (fun i hi => by
      simpa only [pow_succ,(hst i hi).1,(hst i hi).2,mul_assoc] using h i (hS hi))
  subst s
  have full (i) (hi : i ∈ T) : i.1^m = 1 ∧ (v*i.2)^m = t := by
    have hr' := Polar.half_sign hm (a i hi).1
    rw [one_mul] at hr'
    obtain ⟨w,hw,ew⟩ := ht.rel (Polar.half_sign hm (a i hi).2)
    have hf := f i hi _ w hr' hw (hr _ _ (by
      simpa only [pow_succ,ew,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h i hi))
    rw [ew,hf.2,mul_one]
    exact ⟨hf.1,rfl⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  have hy := unit_ne (roots_unit (by omega) (a i hi).2)
  refine ⟨(v*i.2)⁻¹*v,mul_ne_zero (inv_ne_zero hy) hv,?_⟩
  intro j hj
  rw [Directions.mem_roots hm,Directions.mem_roots hm,one_mul,mul_assoc,
    mul_pow (v*i.2)⁻¹,inv_pow,(full j hj).1,(full j hj).2,(full i hi).2,
    inv_mul_cancel₀ ht.ne]
  exact ⟨rfl,rfl⟩

theorem bound32 (g : Steps T F) (free : Free T Prod.fst Prod.snd F.Holds)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (he : ∀ p ∈ T, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f)=D*p.1*p.2)
    (hh : 0 < h) (hv : v ≠ 0) (a : Scaled T Prod.fst Prod.snd h 1 v) :
    T.card ≤ 32 := by
  induction h using Nat.strong_induction_on generalizing v with
  | ind h ih =>
    rcases Nat.even_or_odd h with ho|ho
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp ho
      rcases Nat.even_or_odd m with hm|hm
      · by_contra! hc
        obtain ⟨v',hv',ha⟩ := halve32 (by omega) hm a hv g free hc
        exact hc.not_ge (ih m (by omega) (by omega) hv' ha)
      exact torsion_twin_twice_scaled hm hv hd hf hD a he
    exact (torsion_twin_odd_scaled hh ho one_ne_zero hv hd hf hD a he).trans
      (by split <;> decide)

end Anchor

end Directions.Biquad
