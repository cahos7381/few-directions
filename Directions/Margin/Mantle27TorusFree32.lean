module

public import Directions.Margin.Mantle27TorusRotatedTwice

/-!
# Sharp linear threshold for the dyadic descent with both scales
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Frame

variable {A : Frame} {S : Finset (ℂ × ℂ)} {h m : ℕ} {u v : ℂ}

theorem linear_move
    (h₀ : A.R.eval 0 ≠ 0)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2)
    {e : ℕ} (hh : 0 < h) (hc : e.Coprime h) (hu : u ≠ 0) (hv : v ≠ 0)
    (sc : Scaled S Prod.fst Prod.snd h u v) :
    ∃ G : Probe, G.Valid A.R.natDegree ∧ G.U.eval 0 ≠ 0 ∧
      ∀ p ∈ S, G.Holds A.r ((u*p.1)^e) ((v*p.2)^e) := by
  let B := A.base.scale A.r u⁻¹ v⁻¹
  have hb : B.U.eval 0 ≠ 0 := by
    unfold B
    rw [Probe.scaled_zero]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu))
      (pow_ne_zero _ (inv_ne_zero hv))) (base_zero h₀)
  have hvb : B.Valid A.R.natDegree := Probe.scale_valid _ (base_valid h₀) (base_zero h₀)
    (inv_ne_zero hu) (inv_ne_zero hv)
  obtain ⟨f,hf,ht⟩ := transport hh hc hb
  let G := B.move f
  have hg : G.U.eval 0 ≠ 0 := by
    simp only [G,Probe.move,Probe.moved_zero,hf,ne_eq,one_ne_zero,not_false_eq_true]
  have hvg : G.Valid A.R.natDegree := Probe.move_valid hvb (hf.trans_ne one_ne_zero)
  refine ⟨G,hvg,hg,?_⟩
  intro p hp
  apply Probe.move_holds hh (sc p hp).1 (sc p hp).2 ht
  apply Probe.scale_iff.mpr
  rw [inv_mul_cancel_left₀ hu,inv_mul_cancel_left₀ hv]
  exact base_iff.mpr (he p hp)

theorem halve32 (hm : 0 < m) (hmm : Even m)
    (ha : A.r = 0) (hp : A.R = twin)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2)
    (hu : u ≠ 0) (hv : v ≠ 0) (sc : Scaled S Prod.fst Prod.snd (2*m) u v)
    (hf : Free S Prod.fst Prod.snd A.F.Holds)
    (hc : 32 < S.card) :
    ∃ u' v' : ℂ, u' ≠ 0 ∧ v' ≠ 0 ∧ Scaled S Prod.fst Prod.snd m u' v' := by
  have hcop : (m+1).Coprime (2*m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_two_right,Nat.odd_iff]
      rw [Nat.even_iff] at hmm
      omega
    rw [Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  have h₀ : A.R.eval 0 ≠ 0 := by rw [hp]; exact twin_zero_ne
  have hp' : A.price = 8 := by rw [price,hp,twin_degree]
  obtain ⟨G,hg,hg',hg''⟩ := linear_move h₀ he (by omega) hcop hu hv sc
  obtain ⟨s,t,hs,ht,T,hT,hc',hst⟩ := sc.part hm
  have hh := Probe.scale_valid A.r hg hg' (mul_ne_zero hs.ne hu) (mul_ne_zero ht.ne hv)
  have hr := linear hh (twin_nonsplit ha hp) (fun p h => he p (hT h))
    (fun p h => right_ne_zero_of_mul (unit_ne (roots_unit (by omega) (sc p (hT h)).2)))
    (by omega) (fun p h => Probe.scale_iff.mpr (by
      simpa only [pow_succ,(hst p h).1,(hst p h).2,mul_assoc] using hg'' p (hT h)))
  have full (p) (h : p ∈ S) : (u*p.1)^m = s ∧ (v*p.2)^m = t := by
    obtain ⟨r,hr',er⟩ := hs.rel (Polar.half_sign hm (sc p h).1)
    obtain ⟨w,hw,ew⟩ := ht.rel (Polar.half_sign hm (sc p h).2)
    have hs' := hf p h r w hr' hw (hr.implies (Probe.scale_iff.mpr (by
      simpa only [pow_succ,er,ew,mul_assoc,mul_left_comm,mul_comm] using hg'' p h)))
    rw [er,ew,hs'.1,hs'.2,mul_one,mul_one]
    exact ⟨rfl,rfl⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have hx := unit_ne (roots_unit (by omega) (sc i hi).1)
  have hy := unit_ne (roots_unit (by omega) (sc i hi).2)
  refine ⟨(u*i.1)⁻¹*u,(v*i.2)⁻¹*v,mul_ne_zero (inv_ne_zero hx) hu,
    mul_ne_zero (inv_ne_zero hy) hv,?_⟩
  intro j hj
  rw [Directions.mem_roots hm,Directions.mem_roots hm,mul_assoc,mul_assoc,
    mul_pow (u*i.1)⁻¹,mul_pow (v*i.2)⁻¹,inv_pow,inv_pow,(full j hj).1,(full j hj).2,
    (full i hi).1,(full i hi).2,inv_mul_cancel₀ hs.ne,inv_mul_cancel₀ ht.ne]
  exact ⟨rfl,rfl⟩

theorem free32 {d e f D : ℂ} (hh : 0 < h) (ha : A.r = 0) (hp : A.R = twin)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (heq : twinEquation A.F d e f D) (he : ∀ p ∈ S, A.F.Holds p.1 p.2)
    (hfree : Free S Prod.fst Prod.snd A.F.Holds)
    (hu : u ≠ 0) (hv : v ≠ 0) (sc : Scaled S Prod.fst Prod.snd h u v) :
    S.card ≤ 32 := by
  have hPQ (p) (h : p ∈ S) := (heq _ _).mp (he p h)
  induction h using Nat.strong_induction_on generalizing u v with
  | ind h ih =>
    rcases Nat.even_or_odd h with ho|ho
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp ho
      rcases Nat.even_or_odd m with hm|hm
      · by_contra! hc
        obtain ⟨u',v',hu',hv',hs⟩ := halve32 (by omega) hm ha hp he hu hv sc hfree hc
        exact hc.not_ge (ih m (by omega) (by omega) hu' hv' hs)
      exact torsion_twice_all hm hu hv hd hf hD sc hPQ
    exact (torsion_twin_odd_scaled hh ho hu hv hd hf hD sc hPQ).trans (by split <;> decide)

end Frame

end Directions.Biquad
