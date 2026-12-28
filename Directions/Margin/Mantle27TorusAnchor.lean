module

public import Directions.Margin.Mantle27TorusClean

/-!
# Descent preserving the first coordinate scale
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Anchor

variable {T : Finset (ℂ × ℂ)} {F : Fibre} {R : ℂ → ℂ → Prop} {h m : ℕ} {v : ℂ}

structure Test (T : Finset (ℂ × ℂ)) (F : Fibre) (R : ℂ → ℂ → Prop) : Prop where
  linear : ∀ s t : ℂ, Sign s → t ≠ 0 → ∀ S ⊆ T, 8 < S.card →
    (∀ p ∈ S, R (s*p.1) (t*p.2)) → s = 1 ∧ ∀ x y, R (s*x) (t*y) → F.Holds x y
  square : ∀ s t : ℂ, Sign s → t ≠ 0 → ∀ S ⊆ T,
    (∀ p ∈ S, R (s*p.1^2) (t*p.2^2)) → S.card ≤ if s = 1 then 12 else 16

def Steps (T : Finset (ℂ × ℂ)) (F : Fibre) : Prop :=
  ∀ {h e : ℕ} {v : ℂ}, 0 < h → e.Coprime h → v ≠ 0 →
    Scaled T Prod.fst Prod.snd h 1 v →
    ∃ R, Test T F R ∧ ∀ p ∈ T, R (p.1^e) ((v*p.2)^e)

theorem halve (hm : 0 < m) (he : Even m)
    (a : Scaled T Prod.fst Prod.snd (2*m) 1 v) (hv : v ≠ 0)
    (g : Steps T F) (f : Free T Prod.fst Prod.snd F.Holds)
    (hc : 56 < T.card) :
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

theorem bound (g : Steps T F) (f : Free T Prod.fst Prod.snd F.Holds)
    (hh : 0 < h) (hv : v ≠ 0) (a : Scaled T Prod.fst Prod.snd h 1 v) :
    T.card ≤ 56 := by
  induction h using Nat.strong_induction_on generalizing v with
  | ind h ih =>
    rcases Nat.even_or_odd h with he|he
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      rcases Nat.even_or_odd m with hm|hm
      · by_contra! hc
        obtain ⟨v',hv',ha⟩ := halve (by omega) hm a hv g f hc
        exact hc.not_ge (ih m (by omega) (by omega) hv' ha)
      have hcop : (m+2).Coprime (2*m) := by
        apply Nat.Coprime.mul_right
        · rw [Nat.coprime_add_self_left,Nat.coprime_two_right];exact hm
        rw [Nat.coprime_self_add_left,Nat.coprime_two_left];exact hm
      obtain ⟨G,hG,h⟩ := g hh hcop hv a
      have side (s : ℂ) (hs : Sign s) (S : Finset (ℂ × ℂ)) (hS : S ⊆ T)
          (hs' : ∀ p ∈ S, p.1^m = s) :
          S.card ≤ 2*(if s = 1 then 12 else 16) := by
        obtain ⟨t,ht,U,hU,hc,ht'⟩ := larger (T:=S) (fun p => (v*p.2)^m)
          (fun p hp => Polar.half_sign (by omega) (a p (hS hp)).2)
        apply hc.trans
        apply Nat.mul_le_mul_left
        apply hG.square s (t*v^2) hs (mul_ne_zero ht.ne (pow_ne_zero _ hv)) U (hU.trans hS)
        intro i hi
        simpa only [pow_add,hs' i (hU hi),ht' i hi,mul_pow,mul_assoc] using h i (hS (hU hi))
      have h₁ := side 1 (.inl rfl) (T.filter (fun p => p.1^m = 1))
        (filter_subset ..) (fun _ hp => (mem_filter.mp hp).2)
      have h₂ := side (-1) (.inr rfl) (T.filter (fun p => ¬p.1^m = 1))
        (filter_subset ..) (by
          intro p hp
          have hx := Polar.half_sign (by omega) (a p (mem_filter.mp hp).1).1
          rw [one_mul] at hx
          exact hx.resolve_left (mem_filter.mp hp).2)
      norm_num at h₁ h₂
      rw [← card_filter_add_card_filter_not (s:=T) (fun p => p.1^m = 1)]
      omega
    obtain ⟨G,hG,h⟩ := g hh (Nat.coprime_two_left.mpr he) hv a
    have := hG.square 1 (v^2) (.inl rfl) (pow_ne_zero _ hv)
      T (Subset.refl _) (fun i hi => by simpa only [one_mul,mul_pow] using h i hi)
    norm_num at this
    omega

end Anchor
end Directions.Biquad
