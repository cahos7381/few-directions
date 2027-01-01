/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.OneSideContact
public import Power31.Repeated.ObserverInput

/-!
# The short contact tests and their one-sided exceptional sets
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Angles.Repeated

open Wiring Rank.Projection Rank.Wild.Drawing

variable {P : Finset ℂ} {K M B D L q t m a R : ℕ} {x y u z : ℂ} {e : ℂ × ℂ}
  {A Λ ε θ τ : ℝ} {W : ℕ → ℝ}

def width (P : Finset ℂ) (k : ℕ) (side : Bool) (t : ℕ) :=
  |tilt P (if side then t+k else t-k) - tilt P t| / 4

def capacity (a R : ℕ) := 2 * (a * (a*R)) + 1

def Mark (P : Finset ℂ) (a R m : ℕ) (e : ℂ × ℂ) (u : ℂ) : Prop :=
  reach e.1 u ≤ reach e.1 e.2 ∧
    ∃ (side : Bool) (ε : ℝ), |ε| = 1 ∧
    OneSide.Gap P (width P (a*R*m) side) (capacity a R * m) ε e ∧
    |tilt P (label P e) - tilt P (tick P e.1 u)| * reach e.1 u ≤
      8 * width P (a*R*m) side (label P e) * reach e.1 e.2

theorem from_contacts {j : ℤ} {s : Bool} {v w : ℂ}
    (hc : Rank.Projection.Clean P) (hj : Raw.valid P j)
    (ht : label P (x,y) = Raw.column P j) (hm : 0 < m)
    (h : OneSide.Contacts P (width P (a*R*m) s) (a*(a*R*m)) θ τ x y u v w) :
    Mark P a R m (x,y) u := by
  refine ⟨h.short,s,θ*τ,by rw [abs_mul,h.sign,h.sense,one_mul],?_,?_⟩
  · obtain ⟨hw,hg⟩ := h.gap hc hj ht
    refine ⟨hw,hg.trans ?_⟩
    unfold capacity
    linarith
  obtain ⟨hu,_,huy⟩ := mem_offDiag.mp h.near_pair
  rw [OneSide.at_witness hc h.pair hu h.distinct huy]
  exact (mul_le_mul h.near_change h.near_side (abs_nonneg _)
    (mul_nonneg (by norm_num) h.width.le)).trans_eq (by ring)

def spill (P : Finset ℂ) (q D L a R m : ℕ) (A : ℝ) :=
  let H := OneSide.horizon q D L A * ((capacity a R * m:ℕ):ℝ)
  let f := fun b ε =>
    OneSide.steps P L (capacity a R * m) A H ε (width P (a*R*m) b)
  (f true 1 ∪ f true (-1)) ∪ (f false 1 ∪ f false (-1))

def factor (q D L a R : ℕ) (A : ℝ) :=
  max 1 (OneSide.horizon q D L A * capacity a R)

theorem factor_one (q D L a R : ℕ) (A : ℝ) : 1 ≤ factor q D L a R A := le_max_left ..

theorem mark_close (q D : ℕ) (hA : 8 ≤ A) (he : e ∈ P.offDiag)
    (hs : TwoSided P A L e) (hu : u ∈ P) (hd : e.1 ≠ u)
    (h : Mark P a R m e u) (ho : e ∉ spill P q D L a R m A) :
    length P (e.1,u) e.2 * reach e.1 u ≤ factor q D L a R A * m * reach e.1 e.2 := by
  obtain ⟨h₁,s,ε,hε,hg,h₂⟩ := h
  by_contra! h₃
  apply ho
  have hm : (OneSide.horizon q D L A * ((capacity a R * m:ℕ):ℝ)) * reach e.1 e.2 ≤
      length P (e.1,u) e.2 * reach e.1 u := by
    rw [Nat.cast_mul,←mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)) (abs_nonneg _)) h₃.le
  have h₄ : e ∈ OneSide.steps P L (capacity a R * m) A
      (OneSide.horizon q D L A * ((capacity a R * m:ℕ):ℝ)) ε (width P (a*R*m) s) := by
    refine mem_filter.mpr ⟨he,hs,hg,u,hu,hd,h₁,h₂.trans ?_,hm⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hg.1.le) (abs_nonneg _)
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hε with rfl|rfl <;> cases s <;>
    simp only [spill,mem_union] <;> tauto

theorem union_cost {ι : Type*} [DecidableEq ι] {E F : Finset ι} {n : ℕ}
    (he : 2*q*E.card ≤ n) (hf : 2*q*F.card ≤ n) :
    q*(E ∪ F).card ≤ n := by
  have h := Nat.mul_le_mul_left q (card_union_le E F)
  linarith only [h,he,hf]

theorem spill_bound (q D L a R : ℕ) (hA : 8 ≤ A)
    (hc : Rank.Projection.Clean P) (hb : LineBound P B)
    (hn : 0 < P.card) (hh : 18*(12*(2*(2*(2*q))+1))*B ≤ P.card)
    (hl : (lines P).card ≤ D*P.card) (hm : 0 < m) :
    q * (spill P (2*(2*q)) D L a R m A).card ≤ P.card^2 := by
  have hu : 0 < capacity a R * m := by unfold capacity;positivity
  have h (s : Bool) (ε : ℝ) (he : |ε| = 1) :=
    (OneSide.steps_bound (2*(2*q)) D L (by linarith : 1 ≤ A)
      he hc hb hn hh hl hu (width P (a*R*m) s)).le
  dsimp only [spill]
  apply union_cost <;> apply union_cost <;> exact h _ _ (by norm_num)

def lineMarks (P : Finset ℂ) (L a R m H : ℕ) (A : ℝ) :=
  P.offDiag.filter fun e =>
    TwoSided P A L e ∧ ∃ u ∈ P, e.1 ≠ u ∧
      m^2 ≤ length P (e.1,u) e.2 ∧ length P (e.1,u) e.2 ≤ H ∧
      Mark P a R m e u ∧
      ∃ Z ⊆ P, u ∈ Z ∧ m ≤ Z.card ∧ ∀ z ∈ Z,
        e.1 ≠ z ∧ tick P e.1 z = tick P e.1 u ∧ reach e.1 z ≤ reach e.1 u

def ratioMarks (P : Finset ℂ) (L a R b H : ℕ) (A α : ℝ) :=
  P.offDiag.filter fun e =>
    TwoSided P A L e ∧ ∃ u ∈ P, e.1 ≠ u ∧ ∃ z ∈ P,
      Rich.combine (1-α) α (e.1,u) = z ∧
      (e.1 ≠ z → tick P e.1 z = tick P e.1 u) ∧
      b ≤ length P (e.1,u) e.2 ∧ length P (e.1,u) e.2 ≤ H ∧
      Mark P a R 1 e u ∧ reach e.1 z ≤ reach e.1 u

theorem line_inclusion (q D L a R m H : ℕ) (hA : 8 ≤ A) :
    lineMarks P L a R m H A ⊆ spill P q D L a R m A ∪
      lineEdges P L m H A (factor q D L a R A) := by
  intro e he
  obtain ⟨he,hs,u,hu,hd,h₁,h₂,hg,Z,hZ,h₃,h₄,h₅⟩ := mem_filter.mp he
  rw [mem_union]
  refine or_iff_not_imp_left.mpr fun ho => mem_filter.mpr
    ⟨he,hs,u,hu,hd,h₁,h₂,Z,hZ,h₃,h₄,?_⟩
  intro z hz
  obtain ⟨hx,ht,hr⟩ := h₅ z hz
  exact ⟨hx,ht,(mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans
    (mark_close q D hA he hs hu hd hg ho)⟩

theorem ratio_inclusion (q D L a R b H : ℕ) (hA : 8 ≤ A) (α : ℝ) :
    ratioMarks P L a R b H A α ⊆ spill P q D L a R 1 A ∪
      ratioEdges P L b H A (factor q D L a R A) α := by
  intro e he
  obtain ⟨he,hs,u,hu,hd,z,hz,h₁,h₂,h₃,h₄,hg,hr⟩ := mem_filter.mp he
  rw [mem_union]
  apply or_iff_not_imp_left.mpr
  intro ho
  have h := mark_close q D hA he hs hu hd hg ho
  rw [Nat.cast_one,mul_one] at h
  exact mem_filter.mpr ⟨he,hs,u,hu,hd,z,hz,h₁,h₂,h₃,h₄,h,
    (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans h⟩

end Directions.BandGap.Lift.Angles.Repeated
