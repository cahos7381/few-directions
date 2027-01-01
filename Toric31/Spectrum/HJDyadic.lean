/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Spectrum.HJRich

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Joint

open Label Fibres Levels RealModel GrowthTypes
open scoped Pointwise Topology

variable {d n m h D r s f N : ℕ} {B : Finset (Grid d)}
variable {T : Finset Point} {p z w : Point} {q : Fin d → ℂ} {L U : Finset ℂ}

variable {k a j u : ℕ}

theorem dyadic_ratio (n : ℕ) :
    ∃ u : ℕ, 2^u ∣ n.totient ∧ n≤2*(2^u*n.totient) ∧ (Odd n → n≤2^u*n.totient) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h₀ : n=0
    · subst n
      exact ⟨0,by simp⟩
    by_cases h₁ : n=1
    · subst n
      exact ⟨0,by simp⟩
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd h₁
    have hm : 0<m := Nat.pos_of_ne_zero (right_ne_zero_of_mul h₀)
    have hp' := hp.two_le
    obtain ⟨u,hu,h,h'⟩ := ih m (by nlinarith)
    by_cases hd : p∣m
    · rw [Nat.totient_mul_of_dvd hd]
      refine ⟨u,dvd_mul_of_dvd_right hu _,?_,?_⟩
      · exact (Nat.mul_le_mul_left p h).trans_eq (by ring)
      exact fun ho => (Nat.mul_le_mul_left p (h' (Nat.odd_mul.mp ho).2)).trans_eq (by ring)
    by_cases h₂ : p=2
    · subst p
      have ho := Nat.not_even_iff_odd.mp (fun he => hd he.two_dvd)
      rw [Nat.totient_two_mul_of_odd ho]
      exact ⟨u,hu,Nat.mul_le_mul_left _ (h' ho),by simp⟩
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
    have he₂ : 2∣p-1 := by
      obtain ⟨v,hv⟩ := hp.odd_of_ne_two h₂
      exact ⟨v,by omega⟩
    have hl : p≤2*(p-1) := by omega
    refine ⟨u+1,?_,?_,?_⟩
    · rw [pow_succ']
      exact Nat.mul_dvd_mul he₂ hu
    · exact (Nat.mul_le_mul hl h).trans_eq (by rw [pow_succ]; ring)
    intro ho
    exact (Nat.mul_le_mul hl (h' (Nat.odd_mul.mp ho).2)).trans_eq (by rw [pow_succ]; ring)

theorem common_bound (ha : a∣m) (hb : a∣n) (he : m≠n)
    (h₁ : m≤n+k) (h₂ : n≤m+k) : a≤k := by
  rcases lt_or_gt_of_ne he with h|h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hb ha)
    omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub ha hb)
  omega

theorem dyadic_bound (hm : 2^k ∣ m) (hn : 2^u ∣ n) (he : m≠n)
    (h₁ : m≤n+k) (h₂ : n≤m+k) : 2^u≤k := by
  rcases le_total u k with h|h
  · exact common_bound ((Nat.pow_dvd_pow _ h).trans hm) hn he h₁ h₂
  have hl := common_bound hm ((Nat.pow_dvd_pow _ h).trans hn) he h₁ h₂
  exact (Nat.lt_two_pow_self.not_ge hl).elim

theorem near_cap (d : ℕ) (hm : 2^k ∣ m) (hk : k<m) (he : m≠n)
    (h₁ : m≤n+k) (h₂ : n≤m+k) : cap d n ≤ 4*k*(d+1)*m := by
  by_cases hn : cap d n=0
  · omega
  obtain ⟨f,N,hf,hN,hn',hu⟩ := (le_cap_iff (Nat.pos_of_ne_zero hn)).mp le_rfl
  obtain ⟨u,hu',hf',_⟩ := dyadic_ratio f
  have hv : 2^u∣n := hu'.trans ⟨N,hn'⟩
  have hd := dyadic_bound hm hv he h₁ h₂
  calc
    cap d n ≤ f*(d+N) := hu
    _ ≤ (2*(2^u*f.totient))*((d+1)*N) :=
      Nat.mul_le_mul hf' (by nlinarith)
    _ = 2*(2^u)*(d+1)*n := by rw [hn']; ring
    _ ≤ 2*k*(d+1)*(2*m) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)) (by omega)
    _ = 4*k*(d+1)*m := by ring
end Toric.Joint

end ComplexGap


end Directions.Critical
