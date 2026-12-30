module

public import Addenda.Asymptotics.Burst29Independent

/-!
# A linear number of failures for every finite list, including zero

The list can be chosen after seeing all gaps and may contain negative,
zero or arbitrarily small values. Only the central labels need satisfy
the single local multiplicity bound.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Burst

open scoped Classical

open Steps

variable {r K L A B D q : ℕ} {x : Fin r → ℝ}

theorem Free.separated (h : Free x L K) (hl : 0 < L) {i j : Fin r} (hne : i ≠ j) :
    1 ≤ (K:ℝ)*|x i-x j| := by
  let m (a : Fin r) : ℤ := (if a = i then 1 else 0)-(if a = j then 1 else 0)
  have hm (a) : |m a| ≤ (L:ℤ) := by
    rw [abs_le]
    unfold m
    split_ifs <;> omega
  have hn : ∃ i, m i ≠ 0 := ⟨i,by simp [m,hne]⟩
  have ht : ∑ a, (m a:ℝ)*x a = x i-x j := by
    simp [m,sub_mul,ite_mul,sum_sub_distrib]
  rw [← ht]
  exact h m hm hn

theorem Free.off {x : Fin (r+1) → ℝ} (h : Free x 1 K)
    (hh : 3*K ≤ A) (g : Fin r → ℝ) : ∃ i, ∀ j, 1 < (A:ℝ)*|x i-g j| := by
  by_contra! hn
  choose f hf using hn
  apply Fintype.not_injective_of_card_lt f (by simp)
  intro i j hij
  by_contra hne
  have hi := hf i
  rw [hij] at hi
  have h₁ := h.separated (by decide) hne
  have h₂ := abs_sub_le (x i) (g (f j)) (x j)
  rw [abs_sub_comm (g (f j))] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (show 3*(K:ℝ) ≤ A by exact_mod_cast hh)
    (abs_nonneg (x i-x j))
  linarith only [hi,hf j,h₁,h₃,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) A)]

def misses (S : Finset ℝ) (A : ℕ) (μ : ℝ) (a b : ℕ) (g : Fin r → ℝ) : Finset ℕ :=
  (Ico a b).filter fun i => ∀ j, 1 < (A:ℝ)*|gap S μ i-g j|

theorem inside {S : Finset ℝ} {μ d : ℝ} {a b M : ℕ} {g : Fin r → ℝ}
    (hh : 3*K ≤ A) (ha : a ≤ rank S d) (hb : rank S d ≤ b)
    (hs : rank S d ∉ buffer (insert a (insert b (misses S A μ a b g))) M) :
    ¬Found S μ d (r+1) 1 M K := by
  rintro ⟨p,hp,h⟩
  obtain ⟨i,hi⟩ := h.off hh g
  let U := insert a (insert b (misses S A μ a b g))
  have hu (j) (hj : j ∈ U) : rank S d+M < j ∨ j+M < rank S d := by
    by_contra! he
    exact hs (mem_biUnion.mpr ⟨j,hj,mem_Icc.mpr ⟨by omega,by omega⟩⟩)
  have h₁ := hu a (by simp [U])
  have h₂ := hu b (by simp [U])
  obtain ⟨_,he,hf⟩ := hp i
  have hg : p i ∈ misses S A μ a b g :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hi⟩
  have := hu (p i) (mem_insert_of_mem (mem_insert_of_mem hg))
  omega

theorem dispersed (r H : ℕ) (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) :
    ∃ A N : ℕ, 2 ≤ A ∧
    ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B →
      N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ μ : ℝ, 0 < μ → μ ≤ B*(P.card:ℝ) →
      ∀ a b : ℕ, ∀ E : Finset (ℂ × ℂ), P.card^2 ≤ q*E.card →
        (∀ e ∈ E, Long P B e ∧ |angle e| ≤ B ∧ Light (slopeSet P) H μ (angle e) ∧
          a ≤ tick P e.1 e.2 ∧ tick P e.1 e.2 ≤ b) →
        ∀ g : Fin r → ℝ, P.card ≤ A*(misses (slopeSet P) A μ a b g).card := by
  obtain ⟨M,K,N,_,_,_,h⟩ := independent H (r+1) (show 0 < 1 by decide) hd hb
    (show 0 < 2*q by positivity)
  let A := 2+3*K+8*q*(2*M+1)
  let N' := N+16*q*(2*M+1)
  refine ⟨A,N',by unfold A; omega,fun P hp hP hn hm hc μ hμ hμ' a b E hg he g => ?_⟩
  by_contra! hf
  obtain ⟨F,hF,h₁,h₂⟩ := Steps.clear (q:=q) (M:=M) hp (fun e hx => (he e hx).1.mem)
    (by unfold A; omega) (by unfold N' at hn; omega) hf a b
  have h₃ : 2*q*F.card < P.card^2 := by
    apply h P hp hP (by unfold N' at hn; omega) hm hc μ hμ hμ'
    intro e hx
    obtain ⟨ha,hb',hs,hl,hu⟩ := he e (hF hx)
    exact ⟨ha,hb',hs,inside (by unfold A; omega) hl hu (h₂ e hx)⟩
  linarith only [h₁,h₃,hg,Nat.zero_le (P.card^2)]

end Directions.BandGap.Escape28.Clock.Burst
