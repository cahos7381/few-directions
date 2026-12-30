module

public import Addenda.Limits.ScaleBox
public import Addenda.Configurations.TightLimit

/-!
# A uniform positive separation of all labels in compact frames
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Scale

open scoped Classical
open Gauge Parcel Atlas
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l o r₁ r₂ : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

open Filter
open scoped Topology
variable {α : Type} {F : Filter α} {w : α → ι → ℂ} {g : α → ι → ℂ}

variable [Fintype ι]

def gap (x y : ι → ℂ) (i j : ι) := ‖x i-x j‖ + ‖y i-y j‖

omit [Fintype ι] in
theorem gap_nonneg (x y : ι → ℂ) (i j : ι) : 0 ≤ gap x y i j :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem gap_pos (h : separate univ x y) (hn : i≠j) : 0 < gap x y i j := by
  rcases eq_or_ne (x i) (x j) with hx|hx
  · have hy : y i≠y j := fun he => hn (h _ (mem_univ _) _ (mem_univ _) hx he)
    exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_sub_pos_iff.mpr hy)
  exact add_pos_of_pos_of_nonneg (norm_sub_pos_iff.mpr hx) (norm_nonneg _)

omit [Fintype ι] in
theorem ratio.gap_eq (h : ratio x y i j k l t) :
    gap x y i j=‖t‖ * gap x y k l := by
  rw [gap,gap,h.1,h.2,norm_mul,norm_mul,mul_add]

omit [Fintype ι] in
theorem Box.gap_le (h : Box x y) (i j : ι) : gap x y i j ≤ 4 := by
  unfold gap
  linarith only [norm_sub_le (x i) (x j),norm_sub_le (y i) (y j),h.left i,h.left j,
    h.right i,h.right j]

theorem gap_limit (hx : follows univ w x F) (hy : follows univ g y F) (i j : ι) :
    Tendsto (fun a => gap (w a) (g a) i j) F (𝓝 (gap x y i j)) :=
  (((hx i (mem_univ _)).sub (hx j (mem_univ _))).norm).add
    (((hy i (mem_univ _)).sub (hy j (mem_univ _))).norm)

def short (x y : ι → ℂ) := 2*(rays univ x y).card + 2 < Tight.width (univ : Finset ι).card

def admissible (x y : ι → ℂ) := Box x y ∧ Proper univ x y ∧ short x y

theorem fixed_pair (hn : i≠j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : ι → ℂ, admissible x y → ε ≤ gap x y i j := by
  by_contra! h
  have he (n : ℕ) : ∃ p : (ι → ℂ) × (ι → ℂ),
      admissible p.1 p.2 ∧ gap p.1 p.2 i j < 1/((n:ℝ)+1) := by
    obtain ⟨x,y,h₁,h₂⟩ := h (1/((n:ℝ)+1)) (by positivity)
    exact ⟨(x,y),h₁,h₂⟩
  choose p hp using he
  obtain ⟨x,y,φ,hφ,hx,hy⟩ := Box.cluster (p:=p) fun n => (hp n).1.1
  have ha : ∀ n, Box (p (φ n)).1 (p (φ n)).2 := fun n => (hp _).1.1
  have hs := box_spans ha hx hy
  have hh : separate univ x y :=
    Tight.full_limit hs hx hy (Eventually.of_forall fun n => (hp _).1.2.1)
      (Eventually.of_forall fun n => (hp _).1.2.2).frequently
  have ht : Tendsto (fun n => gap (p n).1 (p n).2 i j) atTop (𝓝 0) :=
    squeeze_zero (fun n => gap_nonneg ..) (fun n => (hp n).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact (gap_pos hh hn).ne (tendsto_nhds_unique (ht.comp hφ.tendsto_atTop)
    (gap_limit hx hy i j))

end Scale

end Directions
