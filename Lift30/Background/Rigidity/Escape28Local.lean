module

public import Lift30.Background.Rigidity.Escape28Gap

/-!
# What a valid window around one actual direction supplies

A window controls the duration of a block of consecutive ranks and also
bounds how many ranks can fit in a bounded interval of rescaled slope.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {S : Finset ℝ} {d e μ : ℝ} {i j L M B K n R T : ℕ}

theorem bounds_iff : |(i:ℝ)-j| ≤ L ↔ i ≤ j+L ∧ j ≤ i+L := by
  rw [abs_le]
  have h₁ : (i:ℝ) ≤ j+(L:ℝ) ↔ i ≤ j+L := by norm_cast
  have h₂ : (j:ℝ) ≤ i+(L:ℝ) ↔ j ≤ i+L := by norm_cast
  rw [← h₁,← h₂]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]

theorem Guarded.near (h : Guarded S B K M μ d) (hk : 2 ≤ K) (hm : 0 < μ)
    (he : e ∈ S) (hr : 2*|μ*(e-d)| < M) :
    Comparison B K ((rank S e:ℝ)-rank S d) (μ*(e-d)) ∧
    |(rank S e:ℝ)-rank S d| ≤ M := by
  have hd := h.mem
  have ht := h.right
  have hl := h.left
  have h₁ : rank S d ≤ rank S e+M := by
    by_contra! hu
    let i := rank S d-M
    have hi : i+M = rank S d := Nat.sub_add_cancel hl
    have hv : rank S e ≤ i := by omega
    have hb := dir_mono hv (show i < S.card by omega)
    have ha := dir_mono (show i ≤ rank S d by omega) (rank_lt hd)
    rw [dir_rank he] at hb
    rw [dir_rank hd] at ha
    have hm' := (h.compare hk (i:=i) (by omega) (by omega)).1
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr ha))] at hm'
    have hh : (i:ℝ)+M = rank S d := by exact_mod_cast hi
    linarith only [hh,hm',hr,mul_le_mul_of_nonneg_left hb hm.le,
      neg_le_abs (μ*(e-d)),neg_le_abs ((i:ℝ)-rank S d)]
  have h₂ : rank S e ≤ rank S d+M := by
    by_contra! hu
    have hb := dir_mono hu.le (rank_lt he)
    have ha := dir_mono (Nat.le_add_right _ _) ht
    rw [dir_rank he] at hb
    rw [dir_rank hd] at ha
    have hm' := (h.compare hk (i:=rank S d+M) (by omega) (by omega)).1
    rw [Nat.cast_add,abs_of_nonneg (mul_nonneg hm.le (sub_nonneg.mpr ha))] at hm'
    linarith only [hm',hr,mul_le_mul_of_nonneg_left hb hm.le,
      le_abs_self (μ*(e-d)),le_abs_self ((rank S d:ℝ)+M-rank S d)]
  have hh := h.compare hk h₁ h₂
  rw [dir_rank he] at hh
  exact ⟨hh,bounds_iff.mpr ⟨h₂,h₁⟩⟩

structure Window (S : Finset ℝ) (L T R : ℕ) (μ d : ℝ) : Prop where
  mem : d ∈ S
  block : ∀ e ∈ S, rank S e ≤ rank S d+L → rank S d ≤ rank S e+L → |μ*(e-d)| ≤ T
  count : ∀ e ∈ S, |μ*(e-d)| ≤ R → rank S e ≤ rank S d+2*R ∧ rank S d ≤ rank S e+2*R
  iso : ∀ e ∈ S, |μ*(e-d)| < 1/2 → e = d

theorem Guarded.iso (h : Guarded S B K M μ d) (hk : 2 ≤ K) (hm : 0 < μ)
    (hw : 0 < M) (he : e ∈ S) (hr : |μ*(e-d)| < 1/2) : e = d := by
  have hu : (1:ℝ) ≤ M := by exact_mod_cast hw
  have hh := (h.near hk hm he (by linarith only [hu,hr])).1.1
  obtain ⟨p,q⟩ := abs_le.mp hh
  have hp : (rank S e:ℝ) < (rank S d:ℝ)+1 := by linarith only [hr,q]
  have hq : (rank S d:ℝ) < (rank S e:ℝ)+1 := by linarith only [hr,p]
  have : rank S e < rank S d+1 ∧ rank S d < rank S e+1 := by exact_mod_cast And.intro hp hq
  exact rank_inj S he h.mem (by omega)

theorem Guarded.window (h : Guarded S B K M μ d) (hk : 2 ≤ K) (hm : 0 < μ)
    (hl : L ≤ M) (ht : (B+1)*L ≤ T) (hr : 2*R < M) : Window S L T R μ d := by
  refine ⟨h.mem,?_,?_,fun _ he hu => h.iso hk hm (by omega) he hu⟩
  · intro e he h₁ h₂
    have hu := (h.compare hk (i:=rank S e) (by omega) (by omega)).2.1
    rw [dir_rank he] at hu
    apply (hu.trans (mul_le_mul_of_nonneg_left (bounds_iff.mpr ⟨h₁,h₂⟩) (by positivity))).trans
    exact_mod_cast ht
  intro e he hu
  have hh : 2*(R:ℝ) < M := by exact_mod_cast hr
  apply bounds_iff.mp
  apply ((h.near hk hm he (by linarith only [hu,hh])).1.1).trans
  push_cast
  linarith only [hu]

theorem Guarded.approx (h : Guarded S B K M μ d) (hk : 2 ≤ K) (hm : 0 < μ)
    (hr : 2*n < M) (ht : M*(n+1) ≤ K) (he : e ∈ S) : Approx n (μ*(e-d)) := by
  intro hu
  have hh : 2*(n:ℝ) < M := by exact_mod_cast hr
  obtain ⟨⟨_,_,z,hz⟩,hv⟩ := h.near hk hm he (by linarith only [hu,hh])
  have ha : (M:ℝ)*(n+1:ℝ) ≤ K := by exact_mod_cast ht
  have hb : (0:ℝ) < K := by positivity
  refine ⟨z,?_⟩
  apply le_of_mul_le_mul_left _ hb
  rw [← mul_div_assoc,mul_one]
  exact hz.trans (hv.trans ((le_div_iff₀ (by positivity)).mpr ha))

end Directions.BandGap.Escape28.Clock
