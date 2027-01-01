/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalLower
public import Critical31.Geometry.CriticalDilation

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Each of the first five off-axis ray pairs consists of singleton rays. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

namespace Chart

variable (C : Chart)

def Thin (i : ℕ) := ∀ j ≤ i, C.d j = 1

theorem thin_mono (h : C.Thin i) (hj : j ≤ i) : C.Thin j :=
  fun k hk => h k (hk.trans hj)

theorem prefix_rank (hi : i < C.r) (h : C.Thin i) :
    idx C.D (C.b i) = idx C.D 0 + 2*i := by
  have e := C.exact_rank hi
  have e' := C.first_rank
  have ht : C.tally i = i := by
    unfold tally
    rw [sum_congr rfl (g:=fun _ => 1) (fun j hj => h j (mem_range.mp hj).le)]
    simp
  rw [ht,h i le_rfl] at e
  rw [h 0 (Nat.zero_le _)] at e'
  omega

theorem prefix_band (hi : i < C.r) (h : C.Thin i) :
    (band C.D 0 (C.b i)).card = 2*i+1 := by
  have := C.prefix_rank hi h
  have := band_card (C.along _ hi) (C.bnn hi)
  omega

theorem prefix_part (hi : i < C.r) (h : C.Thin i) :
    (part C.D 0 (C.b i)).card = 2*i := by
  have := C.prefix_rank hi h
  have := part_card (C.bnn hi) C.D
  omega

theorem after_thin (hi : i+1 < C.r) (h : C.Thin i) :
    (gap C.D (C.b i) (C.b (i+1))).card = (C.U (i+1)).card := by
  have hg := gap_card (C.along i (by omega)) (C.strict _ _ (show i < i+1 by omega) hi)
  have he := C.adjacent hi
  rw [h i le_rfl] at he
  change _ = C.d (i+1)
  omega

theorem early_pull (hi : i+1 < C.r) (h : C.Thin i)
    (hu : u ∈ C.U (i+1)) (hu' : idx (C.U (i+1)) u ≤ 1) :
    Almost C.a (2*i+3) (pull (C.b (i+1)) u) := by
  have hp := C.hU _ hi _ hu
  refine ⟨pull_mono _ hp,?_⟩
  have hh := few_high C.positive (C.hU _ hi) hu hu' (C.plus _ hi) (C.after_thin hi h)
  have hl := in_band hp (fun x hx => C.plus _ hi x hx _ hu) (C.b i)
  rw [C.prefix_band (by omega) h] at hl
  refine (card_le_card ?_).trans ((card_union_le ..).trans
    ((Nat.add_le_add hh hl).trans (by omega)))
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  by_cases h' : C.b i < C.b (i+1)-x/u
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,h'⟩)
  refine mem_union_right _ (mem_filter.mpr ⟨hx,?_,le_of_not_gt h'⟩)
  by_contra! hn
  have hg := C.negative_mem (by omega) (C.plus _ hi x hx _ hu) hn
  rw [neg_sub] at hg
  exact he hg

theorem early (hr : 1 < C.r) (hi : i < C.r) (hs : i < 5) : C.Thin i := by
  induction i with
  | zero =>
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj]
    exact C.first_single hr
  | succ i ih =>
    have h := ih (by omega) (by omega)
    intro j hj
    rcases lt_or_eq_of_le hj with hj|rfl
    · exact h _ (Nat.le_of_lt_succ hj)
    have hp := C.fresh hi
    change 0 < C.d (i+1) at hp
    by_contra hn
    have hm : 1 < (C.U (i+1)).card := by change 1 < C.d (i+1);omega
    have hk : 0 < (C.U (i+1)).card := by omega
    have hh (j : ℕ) (hj : j ≤ 1) (hj' : j < (C.U (i+1)).card) :
        Almost C.a 9 (pull (C.b (i+1)) (value (C.U (i+1)) j)) :=
      (C.early_pull hi h (value_mem hj') ((value_idx hj').le.trans hj)).relax (by omega)
    exact (value_lt (by decide) hm).ne (pull_inject C.large (C.bpos (by omega) hi).ne'
      (C.hU _ hi _ (value_mem hk)) (C.hU _ hi _ (value_mem hm))
      (hh 0 (by decide) hk) (hh 1 le_rfl hm))

end Chart

end Directions.Critical
