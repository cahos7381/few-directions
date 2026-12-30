/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfDyadSharp

/-!
# Uniform distances away from the dyadic place
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {p h m : ℕ} {x z : ℂ} {α β : Γ} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ}

theorem Expands.equidistant (e : Expands v T X Y) (hv : v 2=1) (hh : 0<h)
    (hx : ∀ i∈T,X i∈roots h) (hy : ∀ i∈T,Y i∈roots h) (hj : Set.InjOn Y ↑T)
    {i j k l : ι} (hi : i∈T) (h₁ : j∈T) (h₂ : k∈T) (h₃ : l∈T)
    (hne : i≠j) (hne' : k≠l) : v (X i-X j)=v (X k-X l) ∧ v (Y i-Y j)=v (Y k-Y l) := by
  obtain ⟨q,hq,hq',hf⟩ := Dyad.common e hj hi
  have hu (i) (hi : i∈T) := valroot v hh (hy i hi)
  have step {a b c d} (ha : a∈T) (hb : b∈T) (hc : c∈T) (hd : d∈T) (hab : a≠b) :
      v (Y c-Y d)≤v (Y a-Y b) := by
    by_contra! hlt
    have hs := odd_step hv hh (hx a ha) (hx b hb) (hy a ha) (hy b hb)
      (e.smaller ha hb (fun h => hab (hj ha hb h))) (v.map_sub_le (hu a ha).le (hu b hb).le)
    have ht := odd_step hv hh (hx a ha) (hx b hb) (hx c hc) (hx d hd)
      (by rw [hf a ha b hb,hf c hc d hd];exact mul_lt_mul_of_pos_left hlt hq)
      (e.close hu hc hd).le
    rw [hf a ha b hb,sq] at hs
    rw [hf a ha b hb] at ht
    have hq₁ := lt_of_mul_lt_mul_right hs (show 0≤v (Y a-Y b) from zero_le)
    have hq₂ : v (X c-X d)≤q := by
      rw [hf c hc d hd]
      exact (mul_le_mul_of_nonneg_left (v.map_sub_le (hu c hc).le (hu d hd).le) zero_le).trans_eq
        (mul_one _)
    rw [sq] at ht
    exact ht.not_ge (mul_le_mul hq₂ (hq₂.trans hq₁.le) zero_le zero_le)
  have hs := (step h₂ h₃ hi h₁ hne').antisymm (step hi h₁ h₂ h₃ hne)
  exact ⟨by rw [hf i hi j h₁,hf k h₂ l h₃,hs],hs⟩

theorem ball_smaller (hm : 0<m) (hp : 1<p) (hv : α<1)
    (hh : ∀ y∈roots (p*m),v (y-1)≤α) (hz : z∈roots m) : v (z-1)<α ∨ α=0 := by
  rcases (show 0≤α from zero_le).eq_or_lt with h|h
  · exact Or.inr h.symm
  left
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0<p by omega)
  have ht' := hh t ((mem_roots (by positivity)).mpr (by rw [pow_mul,ht];exact (mem_roots hm).mp hz))
  have hk : 0<p := by omega
  have he (x) (hx : x∈roots p) : v (t-x)≤α := by
    have hy := hh x ((mem_roots (by positivity)).mpr (by rw [pow_mul,(mem_roots hk).mp hx,one_pow]))
    rw [show t-x=(t-1)-(x-1) by ring]
    exact v.map_sub_le ht' hy
  have h₀ := congrArg (Polynomial.eval t)
    (Polynomial.X_pow_sub_one_eq_prod hk (Complex.isPrimitiveRoot_exp p hk.ne'))
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,
    Polynomial.eval_prod,Polynomial.eval_C,ht] at h₀
  rw [h₀,map_prod]
  refine (prod_le_prod he).trans_lt ?_
  rw [prod_const,card_roots hk]
  exact (pow_right_strictAnti₀ h hv hp).trans_eq (pow_one _)

theorem equilateral_count (hp : p.Prime) (hv : v (p:ℂ)<1) (hh : 0<h)
    (hx : ∀ i∈T,X i∈roots h) (hi : Set.InjOn X ↑T)
    (hl : α<1) (he : ∀ i∈T,∀ j∈T,i≠j → v (X i-X j)=α) : T.card≤p := by
  by_contra! ht
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (hp.one_lt.trans ht)
  have hn : 0<α := by
    rw [←he a ha b hb hab]
    exact pos_iff_ne_zero.mpr (by simpa using sub_ne_zero.mpr (fun e => hab (hi ha hb e) : X a≠X b))
  obtain ⟨n,hn',h₀⟩ := circle_ball v hh α
  have hu (i) (hi : i∈T) := unit_ne (roots_unit hh (hx i hi))
  have hs (i) (hi : i∈T) (j) (hj : j∈T) : X i/X j∈roots n := by
    apply (h₀ _).mpr
    refine ⟨(mem_roots hh).mpr (by rw [div_pow,(mem_roots hh).mp (hx i hi),
      (mem_roots hh).mp (hx j hj),div_one]),?_⟩
    rw [Dyad.ratio_level (valroot v hh (hx j hj))]
    by_cases h : i=j
    · rw [h,sub_self,map_zero];exact hn.le
    exact (he i hi j hj h).le
  have hd : p∣n := by
    by_contra h
    have ht' := hs a ha b hb
    have hg := kernel_order hn' ht'
      (fun e => hab (hi ha hb ((div_eq_one_iff_eq (hu b hb)).mp e))) (((h₀ _).mp ht').2.trans_lt hl)
    exact hv.ne (coprime_unit (hp.coprime_iff_not_dvd.mpr h) hg)
  obtain ⟨m,rfl⟩ := hd
  have hm : 0<m := Nat.pos_of_ne_zero (by rintro rfl;rw [mul_zero] at hn';omega)
  let f (i : ι) := (X i/X a)^m
  have hf (i) (hi : i∈T) : f i∈roots p := by
    rw [mem_roots hp.pos]
    unfold f;rw [←pow_mul,mul_comm];exact (mem_roots hn').mp (hs i hi a ha)
  have hj : Set.InjOn f ↑T := by
    intro i hi j hj h
    by_contra he'
    have hz : X i/X j∈roots m := by
      rw [mem_roots hm,←div_div_div_cancel_right₀ (hu a ha) (X i) (X j),div_pow]
      exact (div_eq_one_iff_eq (pow_ne_zero _ (div_ne_zero (hu j hj) (hu a ha)))).mpr h
    have hm' := (ball_smaller hm hp.one_lt hl (fun y hy => ((h₀ y).mp hy).2) hz).resolve_right hn.ne'
    rw [Dyad.ratio_level (valroot v hh (hx j hj)),he i hi j hj he'] at hm'
    exact lt_irrefl _ hm'
  exact ht.not_ge ((card_le_card_of_injOn f hf hj).trans_eq (card_roots hp.pos))

theorem Expands.prime_bound (e : Expands v T X Y) (hp : p.Prime) (hv : v (p:ℂ)<1)
    (hp' : 2<p) (hh : 0<h) (hx : ∀ i∈T,X i∈roots h) (hy : ∀ i∈T,Y i∈roots h)
    (hi : Set.InjOn X ↑T) (hj : Set.InjOn Y ↑T) : T.card≤p := by
  have h₂ : v 2=1 := by
    have hc := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) hp')).symm
    simpa using coprime_unit hc hv
  by_contra! ht
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (hp.one_lt.trans ht)
  apply ht.not_ge
  apply equilateral_count hp hv hh hx hi (e.close (fun _ h => valroot v hh (hy _ h)) ha hb)
  exact fun i hi j hj' hn => (e.equidistant h₂ hh hx hy hj hi hj' ha hb hn hab).1

end Residue
end HalfFan

end Directions.BandGap.Lift
