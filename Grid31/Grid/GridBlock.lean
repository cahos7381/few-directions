/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridLevels

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! A window of integer heights and its equality cases. -/

def block (N : ℕ) (d : ℤ) := Ico (cut (-d)) (cut ((N:ℤ)+1-d))

def parameters (N : ℕ) (d : ℤ) : Finset ℤ :=
  ((block N d) ×ˢ (univ : Finset Bool)).image pair

/-- The first index is either zero or one. In the latter case there
is room for exactly the extra upper level and the offset must be −1. -/
def Placement (N i : ℕ) (d : ℤ) : Prop :=
  (i = 0 ∧ 0 ≤ d ∧ d + level (count N-1) ≤ (N:ℤ)) ∨
  (i = 1 ∧ d = -1 ∧ (N:ℤ)+1 = level (count N))

variable {N i j : ℕ} {d : ℤ}

theorem mem_block : j ∈ block N d ↔ 0 ≤ d + level j ∧ d + level j ≤ (N:ℤ) := by
  rw [block,mem_Ico,cut_le,lt_cut]
  omega

theorem mem_parameters {t : ℤ} :
    t ∈ parameters N d ↔ ∃ y : ℤ, 0 ≤ y ∧ y ≤ (N:ℤ) ∧ 6*(y-d) = height t := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hl,hu⟩ := mem_block.mp (mem_product.mp hz).1
    exact ⟨_,hl,hu,by rw [pair_height];ring⟩
  · rintro ⟨y,hl,hu,he⟩
    obtain ⟨z,rfl⟩ := pair_exists (s:=t) ⟨y-d,he.symm⟩
    rw [pair_height] at he
    exact mem_image.mpr ⟨z,mem_product.mpr ⟨mem_block.mpr (by omega),mem_univ _⟩,rfl⟩

theorem parameters_card (N : ℕ) (d : ℤ) :
    (parameters N d).card = 2*(block N d).card := by
  rw [parameters,card_image_of_injective _ pair_injective,card_product,card_univ,
    Fintype.card_bool,mul_comm]

theorem block_first (d : ℤ) : 0 ≤ d + level (cut (-d)) := by
  have : -d ≤ level (cut (-d)) := cut_le.mp le_rfl
  omega

theorem in_block {j : ℕ} (h : j < (block N d).card) : cut (-d)+j ∈ block N d := by
  rw [block,Nat.card_Ico] at h
  rw [block,mem_Ico]
  omega

theorem height_block_le (N : ℕ) (d : ℤ) : (block N d).card ≤ count N := by
  by_contra! h
  have hi := (mem_block.mp (in_block h)).2
  have hm := block_first d
  have hv := span (cut (-d)) (count N)
  have hn : (N:ℤ) < level (count N) := count_le.mp le_rfl
  omega

theorem placement_of_full (hn : 1000 ≤ N) (h : (block N d).card = count N) :
    Placement N (cut (-d)) d := by
  have hc := count_ge hn
  have hu := (mem_block.mp (in_block (show count N-1 < (block N d).card by omega))).2
  have hl := block_first d
  have hh : (N:ℤ) < level (count N) := count_le.mp le_rfl
  rcases lt_or_ge (cut (-d)) 2 with ha|ha
  · rcases (show cut (-d) = 0 ∨ cut (-d) = 1 by omega) with he|he
    · left
      rw [he,level_zero] at hl
      rw [he,zero_add] at hu
      omega
    · right
      rw [he,level_one] at hl
      rw [he,show 1+(count N-1) = count N by omega] at hu
      omega
  have hs := span_extra (cut (-d)) (count N-1) ha (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ count N)] at hs
  omega

theorem Placement.start (h : Placement N i d) : cut (-d) = i := by
  rcases h with ⟨rfl,h₀,_⟩|⟨rfl,rfl,_⟩
  · exact Nat.eq_zero_of_le_zero (cut_le.mpr (by rw [level_zero];omega))
  apply le_antisymm
  · exact cut_le.mpr (by rw [level_one];omega)
  exact (show 0 < cut (-(-1)) from lt_cut.mpr (by rw [level_zero];omega))

theorem Placement.full (h : Placement N i d) : (block N d).card = count N := by
  apply le_antisymm (height_block_le N d)
  have hc := count_pos N
  have hs := h.start
  have hh : d + level (i+(count N-1)) ≤ (N:ℤ) := by
    rcases h with ⟨rfl,_,hu⟩|⟨rfl,rfl,he⟩
    · simpa
    rw [show 1+(count N-1) = count N by omega]
    omega
  have hv : i+(count N-1) < cut ((N:ℤ)+1-d) := lt_cut.mpr (by omega)
  rw [block,Nat.card_Ico]
  omega

theorem Placement.initial (h : Placement N i d) {j : ℕ} :
    j ∈ block N d ↔ i ≤ j ∧ j < i+count N := by
  have hc := count_pos N
  have he := h.full
  rw [block,Nat.card_Ico,h.start] at he
  rw [block,mem_Ico,h.start]
  omega

theorem Placement.zero (N : ℕ) : Placement N 0 0 := by
  have hc := count_pos N
  exact .inl ⟨rfl,le_rfl,by rw [zero_add];exact lt_count.mp (by omega)⟩

theorem mirror {t : ℤ} (ht : t ∈ parameters N d) : 1-t ∈ parameters N d := by
  have he : height (1-t) = height t := by unfold height;ring
  rw [mem_parameters] at ht ⊢
  simpa only [he]

end Directions.Grid
