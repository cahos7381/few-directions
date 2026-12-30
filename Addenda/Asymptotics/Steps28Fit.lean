module

public import Addenda.Asymptotics.Steps28Patch
public import Addenda.Asymptotics.Escape28Macro

/-!
# Signed short combinations with relative error

The fitted value is at least one and bounds each of its coefficients.
Relative errors add along every interval of successive directions.
The list may be chosen independently for every window.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid

namespace Directions.BandGap.Escape28.Clock.Steps

open scoped Classical

variable {α : Type} [Fintype α] {g : α → ℝ} {S : Finset ℝ}
    {d e f μ t : ℝ} {a b i j Z K M n : ℕ}

def Fit (g : α → ℝ) (K : ℕ) (t : ℝ) : Prop :=
  ∃ m : α → ℤ, 1 ≤ word g m ∧ (∀ i, |(m i:ℝ)| ≤ word g m) ∧
    (K:ℝ)*|t-word g m| ≤ word g m

def gap (S : Finset ℝ) (μ : ℝ) (i : ℕ) : ℝ := μ*(dir S (i+1)-dir S i)

structure Fits (S : Finset ℝ) (g : α → ℝ) (K M : ℕ) (μ d : ℝ) : Prop where
  mem : d ∈ S
  left : M ≤ rank S d
  right : rank S d+M < S.card
  gaps : ∀ i, rank S d ≤ i+M → i < rank S d+M → Fit g K (gap S μ i)

theorem Fit.lower (hk : 2 ≤ K) (h : Fit g K t) : 1/2 ≤ t := by
  obtain ⟨m,hm,_,ht⟩ := h
  have h₁ : (2:ℝ) ≤ K := by exact_mod_cast hk
  linarith only [hm,ht,mul_le_mul_of_nonneg_right h₁ (abs_nonneg (t-word g m)),
    neg_le_abs (t-word g m)]

theorem Fit.weaken {L : ℕ} (h : Fit g K t) (hl : L ≤ K) : Fit g L t := by
  obtain ⟨m,hm,hb,ht⟩ := h
  exact ⟨m,hm,hb,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (abs_nonneg _)).trans ht⟩

theorem Fit.scale (h : Fit g K t) {c : ℝ} (hc : 1 ≤ c) :
    Fit (fun i => c*g i) K (c*t) := by
  obtain ⟨m,hm,hb,ht⟩ := h
  have hw : word (fun i => c*g i) m = c*word g m := by
    simp only [word,zsmul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hu : word g m ≤ c*word g m := le_mul_of_one_le_left (by linarith only [hm]) hc
  have hc' : 0 ≤ c := by linarith only [hc]
  refine ⟨m,by rw [hw]; exact hm.trans hu,fun i => by rw [hw]; exact (hb i).trans hu,?_⟩
  rw [hw,← mul_sub,abs_mul,abs_of_nonneg hc',mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht hc'

def rounded (S : Finset ℝ) (μ : ℝ) : ℕ :=
  (range S.card).sup fun i => ⌊gap S μ i+1/2⌋₊

theorem Fits.guarded (h : Fits S g K M μ d) (hk : 2 ≤ K) :
    Guarded S (rounded S μ) 2 M μ d := by
  refine ⟨h.mem,h.left,h.right,fun i hi hj => ?_⟩
  have hv := (h.gaps i hi hj).lower hk
  have hu : 1 ≤ gap S μ i+1/2 := by linarith only [hv]
  refine ⟨⌊gap S μ i+1/2⌋₊,(Nat.one_le_floor_iff _).mpr hu,
    le_sup (f := fun r => ⌊gap S μ r+1/2⌋₊) (mem_range.mpr (hj.trans h.right)),?_⟩
  change (↑(2:ℕ):ℝ)*|gap S μ i-⌊gap S μ i+1/2⌋₊| ≤ 1
  rw [Nat.cast_ofNat,← abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),← abs_mul,abs_le]
  have hv' := Nat.floor_le (show 0 ≤ gap S μ i+1/2 by linarith only [hu])
  constructor <;> linarith only [hv',Nat.lt_floor_add_one (gap S μ i+1/2)]

def Relative (g : α → ℝ) (K : ℕ) (t : ℝ) : Prop :=
  ∃ m : α → ℤ, (∀ i, |(m i:ℝ)| ≤ |word g m|) ∧ (K:ℝ)*|t-word g m| ≤ |word g m|

theorem chain (hij : i ≤ j) (hv : ∀ r, i ≤ r → r < j → Fit g K (gap S μ r)) :
    ∃ m : α → ℤ, 0 ≤ word g m ∧ (∀ a, |(m a:ℝ)| ≤ word g m) ∧
      (K:ℝ)*|μ*(dir S j-dir S i)-word g m| ≤ word g m := by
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
    exact add_le_add h₂ h₄

theorem Relative.rev (h : Relative g K t) : Relative g K (-t) := by
  obtain ⟨m,hb,he⟩ := h
  have hw : word g (-m) = -word g m := by simp [word]
  refine ⟨-m,?_⟩
  simp only [hw,Pi.neg_apply,Int.cast_neg,abs_neg,neg_sub_neg,abs_sub_comm (word g m) t]
  exact ⟨hb,he⟩

theorem Relative.near (h : Relative g K t) (ht : |t| ≤ 2*(n:ℝ))
    (hK : 1+(2*n+1)*(n+1) ≤ K) : Near g n t := by
  obtain ⟨m,hb,he⟩ := h
  refine ⟨m,?_,hb⟩
  have h₁ : 1+(2*(n:ℝ)+1)*(n+1:ℝ) ≤ K := by exact_mod_cast hK
  have h₂ := abs_sub_abs_le_abs_sub (word g m) t
  rw [abs_sub_comm] at h₂
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(n:ℝ)+1 by positivity)
  linarith only [ht,he,h₂,mul_le_mul_of_nonneg_right h₁ (abs_nonneg (t-word g m))]

theorem Fits.between (h : Fits S g K M μ d)
    (hi : rank S d ≤ i+M ∧ i ≤ rank S d+M)
    (hj : rank S d ≤ j+M ∧ j ≤ rank S d+M) :
    Relative g K (μ*(dir S j-dir S i)) := by
  have forward (a b : ℕ) (ha : rank S d ≤ a+M) (hb : b ≤ rank S d+M) (hab : a ≤ b) :
      Relative g K (μ*(dir S b-dir S a)) := by
    obtain ⟨m,hm,h₁,h₂⟩ := chain hab (fun r hr hu => h.gaps r (by omega) (by omega))
    exact ⟨m,by rw [abs_of_nonneg hm]; exact ⟨h₁,h₂⟩⟩
  rcases le_total i j with hij|hji
  · exact forward _ _ hi.1 hj.2 hij
  have ht := (forward _ _ hj.1 hi.2 hji).rev
  rwa [← mul_neg,neg_sub] at ht

theorem Fits.near_pair (h : Fits S g K M μ d) (hk : 2 ≤ K) (hm : 0 < μ)
    (hr : 2*n < M) (hK : 1+(2*n+1)*(n+1) ≤ K)
    (he : e ∈ S) (hf : f ∈ S) (hte : |μ*(e-d)| ≤ n) (htf : |μ*(f-d)| ≤ n) :
    Near g n (μ*(e-d)-μ*(f-d)) := by
  have hh : 2*(n:ℝ) < M := by exact_mod_cast hr
  have hu (a : ℝ) (ha : a ∈ S) (ht : |μ*(a-d)| ≤ n) :
      rank S d ≤ rank S a+M ∧ rank S a ≤ rank S d+M :=
    (bounds_iff.mp (((h.guarded hk).near le_rfl hm ha (by linarith only [ht,hh])).2)).symm
  have hs := h.between (hu f hf htf) (hu e he hte)
  rw [dir_rank he,dir_rank hf,show μ*(e-f) = μ*(e-d)-μ*(f-d) by ring] at hs
  exact hs.near ((abs_sub ..).trans (by linarith only [hte,htf])) hK

theorem Fits.near (h : Fits S g K M μ d) (hk : 2 ≤ K) (hm : 0 < μ)
    (hr : 2*n < M) (hK : 1+(2*n+1)*(n+1) ≤ K)
    (he : e ∈ S) (hte : |μ*(e-d)| ≤ n) :
    Near g n (μ*(e-d)) := by
  simpa using h.near_pair hk hm hr hK he h.mem hte (by simp)

end Directions.BandGap.Escape28.Clock.Steps
