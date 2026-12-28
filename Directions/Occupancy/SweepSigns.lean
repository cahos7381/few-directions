module

public import Directions.Occupancy.SweepVariation
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Signs of polynomials between consecutive cuts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sweep

open scoped Classical

variable {x y a b c u v w r s : ℝ} {i j m n : ℕ}

def Same (x y : ℝ) : Prop := (x < 0 ↔ y < 0) ∧ (0 < x ↔ 0 < y)

theorem Same.symm (h : Same x y) : Same y x := ⟨h.1.symm,h.2.symm⟩

theorem Same.neg (h : Same x y) : Same (-x) (-y) := by
  simpa [Same] using And.intro h.2 h.1

theorem Same.nonneg (h : Same x y) : 0 ≤ x ↔ 0 ≤ y :=
  by rw [←not_lt,←not_lt,h.1]

theorem Same.nz (h : Same x y) : x ≠ 0 ↔ y ≠ 0 := by
  rw [ne_iff_lt_or_gt,ne_iff_lt_or_gt,h.1,h.2]

theorem Same.mul (h : Same x y) (g : Same a b) : Same (x*a) (y*b) := by
  simp only [true_and,Same,mul_neg_iff,mul_pos_iff,h.1,h.2,g.1,g.2]

theorem Same.div (h : Same x y) (g : Same a b) : Same (x/a) (y/b) := by
  simp only [true_and,Same,div_neg_iff,div_pos_iff,h.1,h.2,g.1,g.2]

theorem Same.sqrt (h : Same x y) : Same (Real.sqrt x) (Real.sqrt y) := by
  simp only [true_and,Same,not_lt_of_ge (Real.sqrt_nonneg _),Real.sqrt_pos,h.2]

theorem positive_sum (x y : ℝ) : 0 < x+y ↔
    (0 < x ∧ (0 ≤ y ∨ 0 < x^2-y^2)) ∨ (0 < y ∧ x^2-y^2 < 0) := by
  constructor
  · intro h
    rcases lt_or_ge 0 x with hx|hx
    · left
      refine ⟨hx,?_⟩
      rcases le_or_gt 0 y with hy|hy
      · exact Or.inl hy
      right
      nlinarith [mul_pos h (sub_pos.mpr (hy.trans hx))]
    right
    have hy : 0 < y := by linarith
    exact ⟨hy,by nlinarith [mul_pos h (sub_pos.mpr (hx.trans_lt hy))]⟩
  rintro (⟨hx,hy|he⟩|⟨hy,he⟩)
  · linarith
  · by_contra! h
    nlinarith [sq_le_sq' (show -(-y) ≤ x by linarith) (show x ≤ -y by linarith)]
  by_contra! h
  nlinarith [sq_le_sq' (show -(-x) ≤ y by linarith) (show y ≤ -x by linarith)]

theorem Same.add (h : Same x y) (g : Same a b) (hd : Same (x^2-a^2) (y^2-b^2)) :
    Same (x+a) (y+b) := by
  have hp {x y a b : ℝ} (h : Same x y) (g : Same a b) (hd : Same (x^2-a^2) (y^2-b^2)) :
      0 < x+a ↔ 0 < y+b := by
    rw [positive_sum,positive_sum,h.2,g.nonneg,hd.2,g.2,hd.1]
  refine ⟨?_,hp h g hd⟩
  have := hp h.neg g.neg (by simpa using hd)
  simpa only [←neg_add,neg_pos] using this

theorem Same.surd (h : Same x y) (g : Same a b) (hr : Same r s) (hn : 0 ≤ r)
    (hd : Same (x^2-a^2*r) (y^2-b^2*s)) :
    Same (x+a*Real.sqrt r) (y+b*Real.sqrt s) := by
  exact h.add (g.mul hr.sqrt) (by rw [mul_pow,mul_pow,Real.sq_sqrt hn,Real.sq_sqrt (hr.nonneg.mp hn)];exact hd)

def Uncut (B : Finset ℝ) (x y : ℝ) := ∀ z ∈ B, Same (x-z) (y-z)

def Guard (m : ℕ) (P : ℝ → ℝ → Prop) := ∃ B : Finset ℝ, B.card ≤ m ∧
  ∀ x y, x ≤ y → Uncut B x y → P x y

variable {P Q : ℝ → ℝ → Prop}

theorem Guard.and (hP : Guard i P) (hQ : Guard j Q) : Guard (i+j) (fun x y => P x y ∧ Q x y) := by
  obtain ⟨B,hb,h⟩ := hP
  obtain ⟨C,hc,g⟩ := hQ
  exact ⟨B ∪ C,(card_union_le ..).trans (Nat.add_le_add hb hc),fun x y he hu =>
    ⟨h _ _ he (fun z hz => hu z (mem_union_left _ hz)),g _ _ he (fun z hz => hu z (mem_union_right _ hz))⟩⟩

theorem Guard.imp (h : Guard i P) (hm : i ≤ m) (hf : ∀ x y, P x y → Q x y) : Guard m Q := by
  obtain ⟨B,hb,h⟩ := h
  exact ⟨B,hb.trans hm,fun x y he hu => hf x y (h x y he hu)⟩


open Polynomial

def Consistent (p : ℝ[X]) (x y : ℝ) := Same (p.eval x) (p.eval y)

theorem poly_guard (p : ℝ[X]) (hp : p.natDegree ≤ m) : Guard m (Consistent p) := by
  by_cases hz : p = 0
  · exact ⟨∅,by simp,fun _ _ _ _ => by simp [Consistent,Same,hz]⟩
  refine ⟨p.roots.toFinset,(Multiset.toFinset_card_le _).trans ((card_roots' p).trans hp),?_⟩
  intro x y hxy h
  by_cases he : x = y
  · simp [Consistent,Same,he]
  have h₀ : 0 ∉ (fun t => p.eval t) '' Set.Icc x y := by
    rintro ⟨z,⟨h₁,h₂⟩,hz'⟩
    have hh := h z (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hz).mpr hz'))
    have hx := (hh.1.not).mpr (not_lt_of_ge (sub_nonneg.mpr h₂))
    have hy := (hh.2.not).mp (not_lt_of_ge (sub_nonpos.mpr h₁))
    apply he
    linarith
  have h₁ : ¬(p.eval x ≤ 0 ∧ 0 ≤ p.eval y) :=
    fun hm => h₀ (intermediate_value_Icc hxy p.continuousOn hm)
  have h₂ : ¬(p.eval y ≤ 0 ∧ 0 ≤ p.eval x) :=
    fun hm => h₀ (intermediate_value_Icc' hxy p.continuousOn hm)
  unfold Consistent Same
  constructor <;> constructor <;> intro hh <;> by_contra! he'
  · exact h₁ ⟨hh.le,he'⟩
  · exact h₂ ⟨hh.le,he'⟩
  · exact h₂ ⟨he',hh.le⟩
  exact h₁ ⟨he',hh.le⟩

end Sweep

end Directions
