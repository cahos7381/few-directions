module

public import Lift30.Flows.SmoothProfile

/-! # Sorted ranks, physical weights and block averages -/

@[expose] public section
noncomputable section
namespace Lift30

open Filter Topology Finset PairSignal

variable {I J : Type*}

/-- Ranks are enumerated from the left endpoint of the observation row.
Only one fixed number of extra ranks is used at a time. -/
structure SortedGrid (D : PairCloud I J) where
  width : ℕ → ℕ
  particle : ℕ → J → ℕ → I
  sorted : ∀ n j, Monotone (fun i => position (D.t n j) (D.pt n (particle n j i)))
  injective : ∀ n j, Function.Injective (particle n j)
  inside : ∀ m : ℕ, ∀ᶠ n in atTop, ∀ j, |D.t n j| < 3/2 →
    ∀ i ≤ width n+m, particle n j i ∈ D.window n
  captures : ∀ᶠ n in atTop, ∀ j, |D.t n j| < 3/2 →
    ∀ i ∈ D.window n, |position (D.t n j) (D.pt n i)| < 1/2 →
      ∃ k < width n, particle n j k = i
  label_count : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    ∀ L : Finset J, (∀ j ∈ L, |D.t n j| < 3/2) → (L.card:ℝ) ≤ C*D.radius n
  grows : Tendsto D.radius atTop atTop

variable {D : PairCloud I J} {M B ε C κ : ℝ} {F : ℝ → ℝ}

namespace SortedGrid

variable (G : SortedGrid D)

def rowPos (n : ℕ) (j : J) (i : ℕ) : ℝ :=
  position (D.t n j) (D.pt n (G.particle n j i))

def rowScore (n : ℕ) (j : J) (i : ℕ) : ℝ :=
  score (D.t n j) (D.c n j) (D.pt n (G.particle n j i))

def blockError (n m : ℕ) (j : J) : ℝ :=
  ∑ i ∈ range (G.width n), |blockMean m (G.rowScore n j) i|

def SmallBlocks : Prop :=
  ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧
    ∀ᶠ n in atTop, ∀ L : Finset J, (∀ j ∈ L, |D.t n j| < 3/2 ∧ |D.c n j| ≤ B) →
      (∑ j ∈ L, G.blockError n m j) ≤ ε*(D.radius n)^2

theorem sorted_sum :
    ∀ᶠ n in atTop, ∀ j, |D.t n j| < 3/2 →
      D.weightedError n (D.t n j) (D.c n j) =
        weightedRow (G.width n) (hat ∘ G.rowPos n j) (G.rowScore n j) := by
  classical
  filter_upwards [G.inside 0,G.captures] with n hin hcap
  intro j hj
  let f := fun i => hat (position (D.t n j) (D.pt n i))*score (D.t n j) (D.c n j) (D.pt n i)
  let s := (range (G.width n)).image (G.particle n j)
  have hs : s ⊆ D.window n := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact hin j hj _ (mem_range.mp hk).le
  have he : (∑ i ∈ s, f i) = ∑ i ∈ D.window n, f i := by
    apply sum_subset hs
    intro i hi hno
    have hout : 1/2 ≤ |position (D.t n j) (D.pt n i)| := by
      by_contra! h
      obtain ⟨k,hk,he⟩ := hcap j hj i hi h
      exact hno (mem_image.mpr ⟨k,mem_range.mpr hk,he⟩)
    unfold f
    rw [hat_outside hout,zero_mul]
  unfold s at he
  rw [sum_image (G.injective n j).injOn] at he
  exact he.symm

theorem score_bound (hm : D.MomentData) (B : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, ∀ᶠ n in atTop, ∀ j, |D.t n j| < 3/2 → |D.c n j| ≤ B →
      ∀ i ≤ G.width n+m, |G.rowScore n j i| ≤ M := by
  obtain ⟨A,hA,hpt⟩ := hm.compact
  let f := fun p : ℝ × ℝ × MacroPoint => |score p.1 p.2.1 p.2.2|
  have hf : Continuous f := by unfold f score; fun_prop
  have hs := isCompact_Icc (a:= -(3/2:ℝ)) (b:=3/2)
  have hK := hs.prod ((isCompact_Icc (a:= -B) (b:=B)).prod hA)
  obtain ⟨M,hM⟩ := (hK.image hf).bddAbove
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro m
  filter_upwards [G.inside m] with n hn
  intro j ht hc i hi
  have hp := hpt n _ (hn j ht i hi)
  apply le_trans _ (le_max_left _ _)
  exact hM (Set.mem_image_of_mem f (show (D.t n j,D.c n j,D.pt n (G.particle n j i)) ∈
    Set.Icc (-(3/2:ℝ)) (3/2) ×ˢ Set.Icc (-B) B ×ˢ A from ⟨abs_le.mp ht.le,abs_le.mp hc,hp⟩))

theorem weighted_blocks (hm : D.MomentData) (hsmall : G.SmallBlocks)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ L : Finset J, (∀ j ∈ L, |D.t n j| < 3/2 ∧ |D.c n j| ≤ B) →
      (∑ j ∈ L, |D.weightedError n (D.t n j) (D.c n j)|) ≤ ε*(D.radius n)^2 := by
  obtain ⟨M,hM,hscore⟩ := G.score_bound hm B
  obtain ⟨m,hm₀,hgrid⟩ := hsmall B hB _ (half_pos hε)
  obtain ⟨C,hC,hcount⟩ := G.label_count
  filter_upwards [G.sorted_sum,hscore m,hgrid,hcount,
    G.grows.eventually_ge_atTop (C*(4*m*M)/(ε/2))] with n he hs hb hc hn
  intro L hL
  have hcard := hc L (fun j hj => (hL j hj).1)
  have hsum : (∑ j ∈ L, |D.weightedError n (D.t n j) (D.c n j)|) ≤
      ∑ j ∈ L, (4*m*M + G.blockError n m j) := by
    apply sum_le_sum
    intro j hj
    rw [he j (hL j hj).1]
    exact hat_block_estimate _ _ _ _ (G.sorted n j) hM hm₀
      (hs j (hL j hj).1 (hL j hj).2)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hsum
  have h₁ := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 4*(m:ℝ)*M)
  have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos hε)).mp hn) (D.pos n).le
  linarith only [hsum,hb L hL,h₁,h₂]

theorem mean_approx (hm : D.MomentData) (hsmall : G.SmallBlocks) (hp : D.Profile F κ) :
    D.MeanApprox F := by
  intro B hB ε hε
  obtain ⟨C,hC,hcount⟩ := G.label_count
  obtain ⟨_,hκ,hprof⟩ := hp
  let a := κ*ε/4
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [hcount,G.weighted_blocks hm hsmall hB ha,hprof B hB _ (div_pos ha hC)]
    with n hc hw hq
  intro L hL
  have hcard := hc L (fun j hj => (hL j hj).1)
  have hsum : (∑ j ∈ L, κ*D.radius n*|D.c n j-F (D.t n j)|) ≤
      ∑ j ∈ L, (|D.weightedError n (D.t n j) (D.c n j)| + a/C*D.radius n) := by
    apply sum_le_sum
    intro j hj
    exact hq _ _ ((hL j hj).1.le.trans (by norm_num)) (hL j hj).2
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hsum
  have hR := D.pos n
  have h₀ := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ a/C*D.radius n)
  have he : C*D.radius n*(a/C*D.radius n) = a*(D.radius n)^2 := by field_simp
  rw [he] at h₀
  apply lt_of_mul_lt_mul_left _ (mul_pos hκ hR).le
  have h₁ : 0 < κ*ε*(D.radius n)^2 := by positivity
  have h₂ := hw L hL
  unfold a at hsum h₀ h₂
  linarith only [hsum,h₀,h₁,h₂]

end SortedGrid

end Lift30
