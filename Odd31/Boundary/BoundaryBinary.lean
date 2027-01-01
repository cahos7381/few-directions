/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundaryRank
public import Lehmer31.Digits.AlphabetBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

namespace Words

/-! A uniform quadratic lower bound for binary polynomials evaluated
at a real number greater than one. No algebraicity assumption is needed. -/

variable {q x : ℝ} {d : ℕ}

def span (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | d+1 => 1+q*span q d

theorem zero (q : ℝ) (d : ℕ) : 0 ∈ words q d := by
  induction d with
  | zero => exact mem_singleton_self _
  | succ d ih => exact mem_next.mpr ⟨_,ih,Or.inl (mul_zero _).symm⟩

theorem bounds (hq : 1<q) (hx : x∈words q d) : 0≤x ∧ x≤span q d := by
  have hp := zero_lt_one.trans hq
  induction d generalizing x with
  | zero =>
    rw [words,mem_singleton] at hx
    subst x
    exact ⟨le_rfl,le_rfl⟩
  | succ d ih =>
    obtain ⟨y,hy,he⟩ := mem_next.mp hx
    have hh := ih hy
    have h₀ := mul_nonneg hp.le hh.1
    have h₁ := mul_le_mul_of_nonneg_left hh.2 hp.le
    rw [span]
    rcases he with rfl|rfl <;> constructor <;> linarith

theorem high (hx : x∈words q d) : q^d + x ∈ words q (d+1) := by
  induction d generalizing x with
  | zero =>
    rw [words,mem_singleton] at hx
    subst x
    exact mem_next.mpr ⟨_,zero q 0,Or.inr (by ring)⟩
  | succ d ih =>
    obtain ⟨y,hy,he⟩ := mem_next.mp hx
    apply mem_next.mpr
    refine ⟨_,ih hy,?_⟩
    rw [pow_succ]
    rcases he with rfl|rfl
    · left;ring
    right;ring

theorem power_mem (q : ℝ) {i : ℕ} (hi : i<d) : q^i ∈ words q d := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero => exact mem_next.mpr ⟨_,zero q d,Or.inr (by ring)⟩
    | succ i => exact mem_next.mpr ⟨_,ih (show i<d by omega),Or.inl (pow_succ' q i)⟩

theorem step (hq : 1<q) (d : ℕ) :
    (words q d).card + d+1 ≤ (words q (d+1)).card := by
  have hp := zero_lt_one.trans hq
  let L := insert (0:ℝ) ((range d).image (fun i => q^i))
  let H := (words q d).image (fun x => q^d+x)
  have hlo (y : ℝ) (hy : y∈L) : y < q^d ∧ y ∈ words q (d+1) := by
    rcases mem_insert.mp hy with rfl|hm
    · exact ⟨pow_pos hp _,zero ..⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    rw [mem_range] at hi
    exact ⟨pow_lt_pow_right₀ hq hi,power_mem q (by omega)⟩
  have hhi (y : ℝ) (hy : y∈H) : q^d≤y ∧ y ∈ words q (d+1) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨le_add_of_nonneg_right (bounds hq hx).1,high hx⟩
  have hd : Disjoint L H :=
    disjoint_left.mpr fun y hy hz => (hlo _ hy).1.not_ge (hhi _ hz).1
  have hs : L ∪ H ⊆ words q (d+1) :=
    union_subset (fun y hy => (hlo _ hy).2) (fun y hy => (hhi _ hy).2)
  have hl : L.card = d+1 := by
    unfold L
    rw [card_insert_of_notMem,card_image_of_injective _ (pow_right_strictMono₀ hq).injective,
      card_range]
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact (pow_pos hp i).ne' hi
  have hh : H.card = (words q d).card :=
    card_image_of_injective _ (fun _ _ he => add_left_cancel he)
  have hu := card_le_card hs
  rw [card_union_of_disjoint hd,hl,hh] at hu
  omega

theorem quadratic (hq : 1<q) (d : ℕ) :
    d*(d+1) ≤ 2*((words q d).card-1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := step hq d
    have h' := card_pos.mpr (show (words q d).Nonempty from ⟨0,zero q d⟩)
    rw [show (d+1)*(d+1+1)=d*(d+1)+2*(d+1) by ring]
    omega

end Words

end Boundary

end Directions.Critical
