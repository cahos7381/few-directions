module

public import Lift30.Local.LocalDriftSum

/-!
# Encoding a two-sided row by its ordered particle pairs

The geometry enters through the incidence identity, linear growth of
the two axes and an averaged rank drift. A crossing is recorded at the
pre-exchange rank of its first particle.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

def intWindow (R N : ℕ) : Finset ℤ := Finset.Icc (-(R*N:ℕ) : ℤ) (R*N:ℕ)

theorem intWindow_mem {R N : ℕ} {i : ℤ} :
    i ∈ intWindow R N ↔ |(i:ℝ)| ≤ (R:ℝ)*N := by
  rw [intWindow,Finset.mem_Icc,abs_le]
  norm_cast

theorem intWindow_card (R N : ℕ) : ((intWindow R N).card:ℝ) = 2*R*N+1 := by
  have hh := Int.card_Icc_of_le (-(R*N:ℕ) : ℤ) (R*N:ℕ) (by omega)
  have he := congrArg (fun z : ℤ => (z:ℝ)) hh
  unfold intWindow
  push_cast at he ⊢
  rw [he]
  ring

theorem intWindow_ratio (R : ℕ) {N : ℕ} (hn : 0 < N) :
    ((intWindow R N).card:ℝ)/N ≤ 2*R+1 := by
  rw [intWindow_card,div_le_iff₀ (by exact_mod_cast hn : 0 < (N:ℝ))]
  have hh : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  linarith

structure CrossingRow where
  v : ℤ → ℝ
  u : ℤ → ℝ
  clock : ℤ → ℝ
  label : ℤ → ℤ → ℤ
  rank : ℤ → ℤ → ℤ
  meet : ∀ i j, u j-u i = (v j-v i)*clock (label i j)
  move : ∀ i k, |(rank i k:ℝ)-i| ≤ |(k:ℝ)|
  near : ∀ i j, |(rank i (label i j):ℝ)-rank j (label i j)| ≤ 1
  C : ℝ
  positive : 0 < C
  growth : ∀ i, |u i| ≤ C*(1+|(i:ℝ)|)
  properClock : ∀ k : ℤ, |(k:ℝ)| ≤ C*(1+|clock k|)

variable {ι F Z : Type*}

def CrossingRow.MeanDrift (r : CrossingRow) (l : Filter ι) (N : ι → ℕ) : Prop :=
  ∀ R : ℕ, ∃ g : ι → ℤ → ℝ,
    (∀ n, ∀ i ∈ intWindow R (N n), 0 ≤ g n i) ∧
    (∀ n, ∀ i ∈ intWindow R (N n), ∀ k : ℤ, |(k:ℝ)| ≤ (R:ℝ)*N n →
      (|(i:ℝ)-r.rank i k-k*r.v i|+1)/N n ≤ g n i) ∧
    Tendsto (fun n => (∑ i ∈ intWindow R (N n), g n i)/(N n:ℝ)) l (𝓝 0)

abbrev Marks (F : Type*) := (ℝ × F) × (ℝ × F)

abbrev MarkedPair (F Z : Type*) := ((ℝ × ℝ) × Marks F) × Z

def CrossingRow.marks (r : CrossingRow) (V : ℤ → F) (p : ℤ × ℤ) : Marks F :=
  ((r.v p.1,V p.1),(r.v p.2,V p.2))

def CrossingRow.start (r : CrossingRow) (V : ℤ → F) (N : ℕ) (Y : ℤ × ℤ → Z)
    (p : ℤ × ℤ) : MarkedPair F Z :=
  ((((p.1:ℝ)/N,(p.2:ℝ)/N),r.marks V p),Y p)

def CrossingRow.event (r : CrossingRow) (V : ℤ → F) (N : ℕ) (S : ℤ → Z)
    (p : ℤ × ℤ) : MarkedPair F Z :=
  ((((r.rank p.1 (r.label p.1 p.2):ℝ)/N,(r.label p.1 p.2:ℝ)/N),r.marks V p),
    S (r.label p.1 p.2))

def CrossingRow.startSum (r : CrossingRow) (V : ℤ → F) (N : ι → ℕ)
    (Y : ι → ℤ × ℤ → Z) (P : ι → Finset (ℤ × ℤ)) (n : ι) (G : RankTest (Marks F) Z) : ℝ :=
  (∑ p ∈ P n, (G (r.start V (N n) (Y n) p) : ℝ))/(N n:ℝ)^2

def CrossingRow.eventSum (r : CrossingRow) (V : ℤ → F) (N : ι → ℕ)
    (S : ι → ℤ → Z) (P : ι → Finset (ℤ × ℤ)) (n : ι) (G : RankTest (Marks F) Z) : ℝ :=
  (∑ p ∈ P n, (G (r.event V (N n) (S n) p) : ℝ))/(N n:ℝ)^2

theorem CrossingRow.nearby (r : CrossingRow) {N : ℕ} (hn : 0 < N)
    {i j k : ℤ} (hk : k = r.label i j) {a b : ℝ}
    (hi : (|(i:ℝ)-r.rank i k-k*r.v i|+1)/N ≤ a)
    (hj : (|(j:ℝ)-r.rank j k-k*r.v j|+1)/N ≤ b) :
    dist ((i:ℝ)/N,(j:ℝ)/N)
      (initialRanks (r.v i) (r.v j) ((r.rank i k:ℝ)/N,(k:ℝ)/N)) ≤ max a b := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hnear : |(r.rank i k:ℝ)-r.rank j k| ≤ 1 := by subst k; exact r.near i j
  rw [Prod.dist_eq]
  apply max_le_max
  · dsimp only [initialRanks]
    rw [Real.dist_eq,div_mul_eq_mul_div,← add_div,← sub_div,abs_div,abs_of_pos hn',
      ← sub_sub]
    exact le_trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hn'.le) hi
  dsimp only [initialRanks]
  rw [Real.dist_eq,div_mul_eq_mul_div,← add_div,← sub_div,abs_div,abs_of_pos hn',← sub_sub]
  apply le_trans _ hj
  apply div_le_div_of_nonneg_right _ hn'.le
  rw [show (j:ℝ)-r.rank i k-k*r.v j =
    ((j:ℝ)-r.rank j k-k*r.v j)-((r.rank i k:ℝ)-r.rank j k) from by ring]
  exact (abs_sub _ _).trans (add_le_add le_rfl hnear)

theorem CrossingRow.marked_nearby [MetricSpace F] [MetricSpace Z]
    (r : CrossingRow) {V : ℤ → F} {N : ℕ} (hn : 0 < N)
    {Y : ℤ × ℤ → Z} {S : ℤ → Z} {d : F → F → Z → Z} {p : ℤ × ℤ}
    (hY : Y p = d (V p.1) (V p.2) (S (r.label p.1 p.2)))
    {k : ℤ} (hk : k = r.label p.1 p.2) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : (|(p.1:ℝ)-r.rank p.1 k-k*r.v p.1|+1)/N ≤ a)
    (hj : (|(p.2:ℝ)-r.rank p.2 k-k*r.v p.2|+1)/N ≤ b) :
    dist (r.start V N Y p)
      (markedMap (fun q => q.1.1) (fun q => q.2.1) (fun q => d q.1.2 q.2.2)
        (r.event V N S p)) ≤ a+b := by
  subst k
  have h := r.nearby hn (i := p.1) (j := p.2) rfl hi hj
  have hm : max a b ≤ a+b := max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)
  dsimp only [start,event,markedMap,pairMap,marks]
  rw [Prod.dist_eq,Prod.dist_eq,hY,dist_self,dist_self]
  exact max_le (max_le (h.trans hm) (add_nonneg ha hb)) (add_nonneg ha hb)

end Directions.BandGap.Lift
