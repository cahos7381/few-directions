module

public import Addenda.Asymptotics.Focus29Pairs

/-!
# Lists with relative error and a common exceptional set

Each edge can choose a different list of arbitrary real values. The
error allowance for an individual gap is a fraction of that gap.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Steps Burst

variable {S : Finset ℝ} {d c : ℝ} {r q L A M K a b : ℕ} {x : Fin r → ℝ}

theorem Robust.separation (h : Robust x 1 K) {i j : Fin r} (hne : i ≠ j) :
    |x i|+|x j| ≤ (K:ℝ)*|x i-x j| := by
  let m (a : Fin r) : ℤ := (if a = i then 1 else 0)-(if a = j then 1 else 0)
  have hm (a) : |m a| ≤ (↑(1:ℕ):ℤ) := by
    rw [abs_le]
    unfold m
    split_ifs <;> omega
  have ht : ∑ a, (m a:ℝ)*x a = x i-x j := by
    simp [m,sub_mul,ite_mul,sum_sub_distrib]
  have hs : ∑ a, |(m a:ℝ)*x a| = |x i|+|x j| := by
    have hh (a : Fin r) : |(m a:ℝ)*x a| = (if a=i then |x a| else 0) +
        (if a=j then |x a| else 0) := by
      by_cases h : a = i
      · subst a
        simp [m,hne]
      by_cases he : a = j
      · subst a
        simp [m,h]
      simp [m,h,he]
    simp [hh,sum_add_distrib]
  rw [← hs,← ht]
  exact h m hm

theorem Robust.off {x : Fin (r+1) → ℝ} (h : Robust x 1 K)
    (hp : ∀ i, 0 < x i) (hh : 2*K ≤ A) (g : Fin r → ℝ) :
    ∃ i, ∀ j, x i < (A:ℝ)*|x i-g j| := by
  by_contra! hn
  choose f hf using hn
  apply Fintype.not_injective_of_card_lt f (by simp)
  intro i j hij
  by_contra hne
  have hi := hf i
  rw [hij] at hi
  have h₁ := h.separation hne
  rw [abs_of_pos (hp i),abs_of_pos (hp j)] at h₁
  have h₂ := abs_sub_le (x i) (g (f j)) (x j)
  rw [abs_sub_comm (g (f j))] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (show 2*(K:ℝ) ≤ A by exact_mod_cast hh)
    (abs_nonneg (x i-x j))
  linarith only [hi,hf j,h₁,h₃,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) A),
    hp i,hp j]

theorem variable_lists (r : ℕ) (hc : c < 2) (hq : 0 < q) :
    ∃ M A N : ℕ, 0 < M ∧ 2 ≤ A ∧
    ∀ P : Finset ℂ, Wiring.Regular P →
      N ≤ P.card → ((lines P).card:ℝ) ≤ c*P.card → ¬Chief P 2 →
      ∀ a b : ℕ, ∀ E ⊆ Sectors.pairs P, P.card^2 ≤ q*E.card →
      (∀ e ∈ E, a ≤ tick P e.1 e.2 ∧ tick P e.1 e.2 ≤ b) →
      ∀ U : Finset ℕ,
      (∀ e ∈ E, ∃ g : Fin r → ℝ, ∀ i ∈ Ico a b, i ∉ U → Index (slopeSet P) M (angle e) i →
        ∃ j, (A:ℝ)*|delta (slopeSet P) i-g j| ≤ delta (slopeSet P) i) →
      P.card ≤ A*U.card := by
  obtain ⟨M,K,N,hM,hK,h⟩ := all_pairs (r+1) (show 0 < 1 by decide) hc
    (show 0 < 2*q by positivity)
  let A := 2*K+8*q*(2*M+1)
  let N' := N+16*q*(2*M+1)
  refine ⟨M,A,N',hM,by unfold A; omega,fun P hp hn hm h₀ a b E he hg hv U hu => ?_⟩
  by_contra! hf
  obtain ⟨F,hF,h₁,h₂⟩ := Steps.clear (q:=q) (M:=M) hp he
    (by unfold A; omega) (by unfold N' at hn; omega) hf a b
  have h₃ : 2*q*F.card < P.card^2 := by
    apply h P hp (by unfold N' at hn; omega) hm h₀ F (hF.trans he)
    intro e hx
    obtain ⟨ha,hb⟩ := hv e (hF hx)
    obtain ⟨g,hg⟩ := hu e (hF hx)
    rintro ⟨p,hp',ht⟩
    obtain ⟨j,hj⟩ := ht.off (fun j => delta_pos (hp' j).1)
      (show 2*K ≤ A by unfold A; omega) g
    let V := insert a (insert b U)
    have h₄ (i) (hi : i ∈ V) : tick P e.1 e.2+M < i ∨ i+M < tick P e.1 e.2 := by
      by_contra! hn
      exact h₂ _ hx (mem_biUnion.mpr ⟨i,hi,mem_Icc.mpr ⟨by omega,by omega⟩⟩)
    have h₅ := h₄ a (by simp [V])
    have h₆ := h₄ b (by simp [V])
    have h₇ : tick P e.1 e.2 ≤ p j+M ∧ p j < tick P e.1 e.2+M := (hp' j).2
    have h₈ : p j ∉ U := fun h' => by
      have := h₄ (p j) (mem_insert_of_mem (mem_insert_of_mem h'))
      omega
    obtain ⟨t,ht'⟩ := hg (p j) (mem_Ico.mpr ⟨by omega,by omega⟩) h₈ (hp' j)
    exact (hj t).not_ge ht'
  linarith only [h₁,h₃,hg,Nat.zero_le (P.card^2)]

end Directions.BandGap.Escape28.Clock.Focus
