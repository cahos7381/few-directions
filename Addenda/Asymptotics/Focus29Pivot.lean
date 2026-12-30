module

public import Addenda.Asymptotics.Focus29Sparse

/-!
# Dispersion measured by rank, with one common right endpoint

All edges in an observation point to one fixed endpoint. Within a block,
the projective readout of their left endpoints is controlled by the span
and the block's own unit. A short rank interval meets at most two blocks.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Burst

variable {P : Finset ℂ} {E F : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {x y z : ℂ}
    {μ d : ℝ} {s : (ℂ × ℂ) → ℝ} {v : ℕ → ℝ} {B C D H A L R T k q n M K i j b : ℕ}

def span (e : ℂ × ℂ) : ℝ := e.2.re-e.1.re
def ordinate (μ d : ℝ) (e : ℂ × ℂ) := readout μ d e.2 - readout μ d e.1
def shift (P : Finset ℂ) (d : ℝ) (e : ℂ × ℂ) := (label P e:ℝ) - rank (slopeSet P) d

theorem span_bounds (hP : Bounded P B) (he : Long P B e) :
    4*τ B ≤ span e ∧ |span e| ≤ 2*B := by
  refine ⟨he.span,?_⟩
  exact (abs_sub ..).trans (by linarith only [(hP e.1 he.fst).1,(hP e.2 he.snd).1])

theorem ordinate_eq (he : Long P B e) (μ d : ℝ) :
    ordinate μ d e = μ*(angle e-d)*span e := by
  unfold ordinate span angle
  rw [readout_sub he.lt.ne',slope_symm]

theorem in_box (hb : 0 < B) (hC : 0 < C) (hP : Bounded P B)
    (he : Long P B e) (hf : Long P B f) (h : e.2 = f.2) (hl : 0 < L)
    (hu : Within P L (rate B C*L) μ (angle e))
    (hi : label P e/L = label P f/L)
    (hs : |span f-span e| < width B (height B C*L)) :
    f.1 ∈ box P B (height B C*L) μ e := by
  have hh := together hl hi
  have ht := hu (angle f) hf.direction hh.2 hh.1
  refine mem_filter.mpr ⟨hf.fst,?_,?_⟩
  · unfold span at hs
    rwa [h,sub_sub_sub_cancel_left,abs_sub_comm] at hs
  rw [he.same μ,h,abs_sub_comm]
  change |ordinate μ (angle e) f| < _
  rw [ordinate_eq hf,abs_mul]
  have hv := mul_le_mul ht (span_bounds hP hf).2 (abs_nonneg _) (Nat.cast_nonneg _)
  apply hv.trans_lt
  have hp : (0:ℝ) < ↑(rate B C) * L := by unfold rate; positivity
  unfold height
  push_cast
  linarith only [hp]

theorem two_blocks {U : Finset ℕ} {w : ℕ → ℕ} (hl : 0 < L)
    (hs : ∀ i ∈ U, ∀ j ∈ U, |(w i:ℝ)-w j| < L) :
    (U.image fun i => w i/L).card ≤ 2 := by
  rcases U.eq_empty_or_nonempty with rfl|h
  · simp
  obtain ⟨i,hi,hm⟩ := U.exists_min_image w h
  have hx : (U.image fun j => w j/L) ⊆ Icc (w i/L) (w i/L+1) := by
    apply image_subset_iff.mpr
    intro j hj
    have hv := bounds_iff.mp (hs j hj i hi).le
    refine mem_Icc.mpr ⟨Nat.div_le_div_right (hm j hj),?_⟩
    apply (Nat.div_le_div_right hv.1).trans
    rw [Nat.add_div_right _ hl]
  apply (card_le_card hx).trans
  rw [Nat.card_Icc]
  omega

theorem narrow {L : ℕ → ℕ} {u : ℕ → ℕ → ℝ} {f : ℕ → ℂ × ℂ}
    (hb : 0 < B) (hC : 0 < C) (hP : Bounded P B) (hl : ∀ k, 0 < L k)
    (he : ∀ i, Long P B (f i)) (ha : ∀ i, (f i).2 = x)
    (hs : ∀ i, Thin P B C L u n (f i)) (hi : Set.InjOn f ↑(range n))
    (d : ℝ) (k : ℕ) (hk : k ≤ n) (U : Finset ℕ) (hu : U ⊆ range n) :
    Narrow (fun i => span (f i)) (fun i => shift P d (f i)) k (L k)
      (width B (height B C*L k)) U := by
  intro hw
  let w (i : ℕ) := label P (f i)
  let b (i : ℕ) := w i/L k
  have hh : (U.image b).card ≤ 2 := by
    apply two_blocks (hl k)
    intro i h₁ j h₂
    have ht := (hw i h₁ j h₂).2
    unfold shift at ht
    rwa [sub_sub_sub_cancel_right] at ht
  have hv (j : ℕ) (hj : j ∈ U.image b) :
      levelCost B C k*(U.filter fun i => b i = j).card ≤ height B C*L k := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
    obtain ⟨hr₁,hr₂⟩ := hs r k hk
    apply le_trans _ hr₂
    apply Nat.mul_le_mul_left
    apply card_le_card_of_injOn (fun i => (f i).1)
    · intro i hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      exact in_box hb hC hP (he r) (he i) ((ha r).trans (ha i).symm)
        (hl k) hr₁ hx'.symm (hw i hx r hr).1
    intro i hx j hy h
    exact hi (hu (mem_filter.mp hx).1) (hu (mem_filter.mp hy).1)
      (Prod.ext h ((ha i).trans (ha j).symm))
  have ht : levelCost B C k*U.card ≤ 2*(height B C*L k) := by
    rw [card_eq_sum_card_image b U,mul_sum]
    apply (sum_le_sum hv).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hh
  have hp : 0 < height B C := by unfold height rate; positivity
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*height B C by positivity)
  unfold levelCost at ht
  linarith only [ht]

end Directions.BandGap.Escape28.Clock.Focus
