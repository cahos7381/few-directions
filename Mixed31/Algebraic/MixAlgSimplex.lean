/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Algebraic.MixAlgVolume

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The simplex case, including an empty list of auxiliary multipliers. -/

namespace ComplexGap

namespace MixedMahler

open Wulff Real Polynomial
open scoped Topology Pointwise

variable {d r n k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x u : ℂ} {P : ℤ[X]}

theorem build {ι : Type*} {D N e : ℕ} {Q : Fin e → ℂˣ} {E : Finset ι}
    {t C J K : ℝ} (F : Data S Q r) (a : ι → ℂ) (l : ι → ℕ)
    (hp : P≠0) (hz : aeval u P=0)
    (hh : 2≤F.c*h) (hn : 1≤n) (hnt : (n:ℝ)≤t)
    (hc : ∀ y∈levels Q (F.m+(N+1)), ∃ i∈E, ∃ z<l i,y⁻¹=u^z*a i)
    (hJ : 1≤J) (hl : ∀ i∈E,1≤l i ∧ (l i:ℝ)≤J*t^(D+1))
    (hw : (↑(F.c*h:ℕ):ℝ)≤J*t^2)
    (he : (E.card:ℝ)≤C*t^D) (hs : ∑ i∈E,(l i:ℝ)≤K*t^(D+1))
    (hq : ((levels Q N).card:ℝ)≤J*t^(D+1)) :
    ∃ Y : Finset ℂ,0∈Y ∧
      log (↑((levels Q N).card*Y.card*n^2:ℕ):ℝ) ≤ MixedSharp.envelope D
        (r*log (Two.M P)*K) (G r P.natDegree C J) (L D r P.natDegree C) t ∧
      Inner S Q N h Y := by
  have ht : 1≤t := le_trans (by exact_mod_cast hn : 1≤(n:ℝ)) hnt
  obtain ⟨Y,h₀,hy,hm⟩ := columns F.w a l hh hc
  have hq₀ := card_pos.mpr (show (levels Q N).Nonempty from ⟨_,Wulff.one Q N⟩)
  exact ⟨Y,h₀,log_total hJ ht hn hnt hq₀ hq h₀
    (log_box hp hz hh hJ ht hl hw he hs hy),F.inner hm⟩

open TaperD

theorem pad (hx : x∈levels q n) :
    ∃ a∈words d n, ∃ j<a 0+1,x⁻¹=(q 0:ℂ)^j*(power q a)⁻¹ := by
  obtain ⟨a,ha,he⟩ := MixedSharp.bounded_word hx
  let t := n-∑ i,a i
  let a' : TaperD.Word d := a+Pi.single 0 t
  have h : a'∈words d n := by
    apply mem_words.mpr
    simp [a',Pi.single_apply,sum_add_distrib,t,Nat.add_sub_of_le ha]
  have hs : power q a'=x*(q 0:ℂ)^t := by
    rw [he]
    simp only [power,a',Pi.add_apply,pow_add,prod_mul_distrib]
    simp [Pi.single_apply,apply_ite]
  refine ⟨a',h,t,by simp [a'],?_⟩
  rw [hs,mul_inv_rev,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (q 0).ne_zero),one_mul]

def a₀ (d r : ℕ) (P : ℤ[X]) := r*log (Two.M P)*(1/(d+1).factorial)

theorem simplex (F : Data S q r) (hp : P≠0) (hz : aeval (q 0:ℂ) P=0)
    (hc : F.c≤c) (hm : F.m≤m) (hn : 2≤n) :
    ∃ Y : Finset ℂ,0∈Y ∧
      log (↑((levels q n).card*Y.card*n^2:ℕ):ℝ) ≤ MixedSharp.envelope d
        (a₀ d r P) (G r P.natDegree 1 c) (L d r P.natDegree 1) (↑(n+(m+2+d):ℕ):ℝ) ∧
      Inner S q n (n*n) Y := by
  let t := n+(m+2+d)
  let N := F.m+(n+1)
  have hnt : n≤t := Nat.le_add_right _ _
  have hN : N+1+d≤t := by unfold N t;omega
  have ht : 1≤t := by omega
  have hC := F.pos.trans_le hc
  have hct : t≤c*t^(d+1) :=
    (Nat.le_self_pow (by omega : d+1≠0) t).trans (Nat.le_mul_of_pos_left _ hC)
  have hh : 2≤F.c*(n*n) :=
    hn.trans ((Nat.le_mul_of_pos_left n (by omega : 0<n)).trans (Nat.le_mul_of_pos_left _ F.pos))
  refine build (D:=d) (E:=words d N) (C:=1) (K:=1/(d+1).factorial) (J:=c)
    F (fun a => (power q a)⁻¹) (fun a => a 0+1) hp hz hh (by omega)
    (Nat.cast_le.mpr hnt) (fun _ hx => pad hx) (by exact_mod_cast hC) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    refine ⟨by omega,?_⟩
    have ha₀ : a 0≤N := (single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ 0)).trans_eq
      (mem_words.mp ha)
    exact_mod_cast (le_trans (by omega : a 0+1≤t) hct)
  · exact_mod_cast Nat.mul_le_mul hc (show n*n≤t^2 by rw [sq];exact Nat.mul_le_mul hnt hnt)
  · rw [one_mul,Khovanskii.card_words]
    exact_mod_cast (Nat.choose_le_pow (N+d) d).trans (Nat.pow_le_pow_left (by omega : N+d≤t) _)
  · rw [←Nat.cast_sum,←Khovanskii.word_unit_sum,MixedSharp.digit_count,one_div,
      inv_mul_eq_div]
    exact (Nat.cast_le.mpr (Nat.choose_le_choose (d+1) hN)).trans
      (MixedSharp.choose_le t (d+1))
  · have hq : (levels q n).card≤t^(d+1) := (Wulff.count q n).trans
      ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (by unfold t;omega) _))
    exact_mod_cast hq.trans (Nat.le_mul_of_pos_left _ hC)

end MixedMahler

end ComplexGap

end Directions.Critical
