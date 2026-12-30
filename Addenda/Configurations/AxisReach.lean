module

public import Addenda.Configurations.AxisLinks

/-!
# Seven expansions suffice for eight terms
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Atoms

variable {S T : Finset Mark} {i j f g : Mark} {K : ℕ}


open Frequency

def seen (X D : Finset ℂ) (K : ℕ) (i : Mark) (n : ℕ) :=
  (marks X).filter fun j => (mon (productOf X) j / mon (productOf X) i)^K ∈ reach D n

theorem expand (g : Ref h K p Y v) (q : Regular X p) (hr : X ⊆ roots h)
    (hi : i ∈ marks X) (n : ℕ) (hn : n < 8) :
    n+1 ≤ (seen X (shifts K Y v) K i n).card := by
  have nz (j) (hj : j ∈ marks X) := unit_ne (roots_unit g.pos (mon_mem g.pos hr (products g.pos hr) hj))
  induction n with
  | zero =>
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,by rw [div_self (nz _ hi),one_pow,reach];simp⟩⟩
  | succ n ih =>
    have hm : seen X (shifts K Y v) K i n ⊆ seen X (shifts K Y v) K i (n+1) :=
      by
        intro j hj
        obtain ⟨hj,hv⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj,reach_mono (mem_insert_self ..) _ hv⟩
    have h₁ := ih (by omega)
    by_cases h₂ : (seen X (shifts K Y v) K i n).card < 8
    · have hs : seen X (shifts K Y v) K i n ⊆ marks X := filter_subset ..
      obtain ⟨j,hj,f,hf,he⟩ := quotient g q hr hs (by omega) h₂
      obtain ⟨hf,hnf⟩ := mem_sdiff.mp hf
      have hd := reach_more (mem_filter.mp hj).2 he
      rw [←mul_pow,mul_comm,div_mul_div_cancel₀ (nz _ (hs hj))] at hd
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h₁ (card_lt_card
        ((ssubset_iff_of_subset hm).mpr ⟨f,mem_filter.mpr ⟨hf,hd⟩,hnf⟩)))
    exact le_trans (by omega) (card_le_card hm)

theorem ratios (g : Ref h K p Y v) (q : Regular X p) (hr : X ⊆ roots h)
    (hi : i ∈ marks X) (hj : j ∈ marks X) :
    (mon (productOf X) j / mon (productOf X) i)^K ∈ reach (shifts K Y v) 7 := by
  have he := eq_of_subset_of_card_le
    (show seen X (shifts K Y v) K i 7 ⊆ marks X from filter_subset ..)
    (by rw [mark_size,q.size];exact expand g q hr hi 7 (by decide))
  exact (mem_filter.mp (he.symm ▸ hj : j ∈ seen X (shifts K Y v) K i 7)).2

end Atoms

end Trace

end Directions
