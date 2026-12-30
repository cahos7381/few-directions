module

public import Addenda.Asymptotics.Burst29Sparse

/-!
# Rank chains that permit zero steps

A short integer combination may now be zero. We charge one additional
unit of error per rank. No lower bound on an individual gap is used.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Burst

open scoped Classical

open Steps

variable {α : Type} [Fintype α] {g : α → ℝ} {S : Finset ℝ}
    {d e f μ t : ℝ} {a b i j A Z K M n : ℕ}

def Match (g : α → ℝ) (K : ℕ) (t : ℝ) : Prop :=
  ∃ m : α → ℤ, 0 ≤ word g m ∧ (∀ i, |(m i:ℝ)| ≤ word g m) ∧
    (K:ℝ)*|t-word g m| ≤ 1+word g m

theorem match_zero (h : (K:ℝ)*|t| ≤ 1) : Match g K t := by
  exact ⟨0,by simpa [word] using h⟩

theorem match_one (i : α) (hi : 1 ≤ g i) (h : (K:ℝ)*|t-g i| ≤ 1) : Match g K t := by
  have hv : 0 ≤ g i := zero_le_one.trans hi
  have he : word g (Pi.single i 1) = g i := by simp [word,Pi.single_apply]
  refine ⟨Pi.single i 1,?_⟩
  rw [he]
  refine ⟨hv,fun j => ?_,h.trans (le_add_of_nonneg_right hv)⟩
  by_cases hj : j = i
  · simpa [hj] using hi
  simpa [Pi.single_apply,hj] using hv

def Covers (S : Finset ℝ) (g : α → ℝ) (K M : ℕ) (μ d : ℝ) : Prop :=
  ∀ i, i+1 < S.card → rank S d ≤ i+M → i < rank S d+M → Match g K (gap S μ i)

def Close (g : α → ℝ) (K M : ℕ) (t : ℝ) : Prop :=
  ∃ m : α → ℤ, (∀ i, |(m i:ℝ)| ≤ |word g m|) ∧
    (K:ℝ)*|t-word g m| ≤ 2*(M:ℝ)+|word g m|

theorem chain (hij : i ≤ j) (hv : ∀ r, i ≤ r → r < j → Match g K (gap S μ r)) :
    ∃ m : α → ℤ, 0 ≤ word g m ∧ (∀ a, |(m a:ℝ)| ≤ word g m) ∧
      (K:ℝ)*|μ*(dir S j-dir S i)-word g m| ≤ (j:ℝ)-i+word g m := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨0,by simp [word]⟩
  | succ j hj ih =>
    obtain ⟨u,hu,h₁,h₂⟩ := ih (fun r hr hr' => hv r hr (Nat.lt_succ_of_lt hr'))
    obtain ⟨v,hv',h₃,h₄⟩ := hv j hj (Nat.lt_succ_self _)
    have hw : word g (u+v) = word g u + word g v := by
      simp only [word,Pi.add_apply,add_zsmul,sum_add_distrib]
    refine ⟨u+v,?_⟩
    rw [hw]
    refine ⟨by linarith only [hu,hv'],fun a => ?_,?_⟩
    · rw [Pi.add_apply,Int.cast_add]
      exact (abs_add_le ..).trans (add_le_add (h₁ a) (h₃ a))
    rw [show μ*(dir S (j+1)-dir S i)-(word g u+word g v) =
      (μ*(dir S j-dir S i)-word g u)+(gap S μ j-word g v) by unfold gap; ring]
    apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (Nat.cast_nonneg _)).trans
    rw [mul_add]
    rw [Nat.cast_succ]
    linarith only [h₂,h₄]


theorem Close.rev (h : Close g K M t) : Close g K M (-t) := by
  obtain ⟨m,hb,he⟩ := h
  have hw : word g (-m) = -word g m := by simp [word]
  refine ⟨-m,?_⟩
  simp only [hw,Pi.neg_apply,Int.cast_neg,abs_neg,neg_sub_neg,abs_sub_comm (word g m) t]
  exact ⟨hb,he⟩

theorem Close.near (h : Close g K M t) (ht : |t| ≤ 2*(n:ℝ))
    (hK : 1+(2*M+2*n+1)*(n+1) ≤ K) : Near g n t := by
  obtain ⟨m,hb,he⟩ := h
  refine ⟨m,?_,hb⟩
  have h₁ : 1+(2*(M:ℝ)+2*(n:ℝ)+1)*(n+1:ℝ) ≤ K := by exact_mod_cast hK
  have h₂ := abs_sub_abs_le_abs_sub (word g m) t
  rw [abs_sub_comm] at h₂
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(M:ℝ)+2*(n:ℝ)+1 by positivity)
  linarith only [ht,he,h₂,mul_le_mul_of_nonneg_right h₁ (abs_nonneg (t-word g m))]


theorem Covers.between (h : Covers S g K M μ d)
    (hi : rank S d ≤ i+M ∧ i ≤ rank S d+M) (his : i < S.card)
    (hj : rank S d ≤ j+M ∧ j ≤ rank S d+M) (hjs : j < S.card) :
    Close g K M (μ*(dir S j-dir S i)) := by
  have forward (a b : ℕ) (ha : rank S d ≤ a+M) (hb : b ≤ rank S d+M)
      (hab : a ≤ b) (hbs : b < S.card) : Close g K M (μ*(dir S b-dir S a)) := by
    obtain ⟨m,hm,h₁,h₂⟩ := chain hab (fun r hr hu => h r (by omega) (by omega) (by omega))
    refine ⟨m,?_⟩
    rw [abs_of_nonneg hm]
    have ht : (b:ℝ) ≤ a+2*(M:ℝ) := by exact_mod_cast (show b ≤ a+2*M by omega)
    exact ⟨h₁,by linarith only [ht,h₂]⟩
  rcases le_total i j with hij|hji
  · exact forward _ _ hi.1 hj.2 hij hjs
  have ht := (forward _ _ hj.1 hi.2 hji his).rev
  rwa [← mul_neg,neg_sub] at ht

theorem Covers.near_pair (h : Covers S g K M μ d) (hw : CountAt S A μ d n)
    (hr : A*(n+1) < M) (hK : 1+(2*M+2*n+1)*(n+1) ≤ K)
    (he : e ∈ S) (hf : f ∈ S) (hte : |μ*(e-d)| ≤ n) (htf : |μ*(f-d)| ≤ n) :
    Steps.Near g n (μ*(e-d)-μ*(f-d)) := by
  have hu (a : ℝ) (ha : a ∈ S) (ht : |μ*(a-d)| ≤ n) :
      rank S d ≤ rank S a+M ∧ rank S a ≤ rank S d+M := by
    have := hw a ha ht
    omega
  have hs := h.between (hu f hf htf) (rank_lt hf) (hu e he hte) (rank_lt he)
  rw [dir_rank he,dir_rank hf,show μ*(e-f) = μ*(e-d)-μ*(f-d) by ring] at hs
  exact hs.near ((abs_sub ..).trans (by linarith only [hte,htf])) hK

theorem Covers.near (h : Covers S g K M μ d) (hd : d ∈ S) (hw : CountAt S A μ d n)
    (hr : A*(n+1) < M) (hK : 1+(2*M+2*n+1)*(n+1) ≤ K)
    (he : e ∈ S) (hte : |μ*(e-d)| ≤ n) :
    Steps.Near g n (μ*(e-d)) := by
  simpa using h.near_pair hw hr hK he hd hte (by simp)

end Directions.BandGap.Escape28.Clock.Burst
