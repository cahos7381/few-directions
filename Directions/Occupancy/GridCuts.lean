module

public import Directions.Occupancy.PairGrid
public import Directions.Occupancy.CircleGraph

/-!
# Counting the grid strips crossing a common height

A quadratic fraction crosses a given height only at zeros of a quadratic
or at poles. Counting both gives four possible input strips.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Strips

open Grid

variable {α : Type*} {T : Finset α} {x y z : α → ℝ} {b c : α → ℕ} {U V : Finset ℝ}
  {L K r s : ℕ}

def Covered (T : Finset α) (b : α → ℕ) (z : α → ℝ) (r : ℕ) : Prop :=
  ∀ w : ℝ, ∃ F : Finset ℕ, F.card ≤ r ∧
    ∀ i ∈ T, ∀ j ∈ T, b i = b j → z i ≤ w → w ≤ z j → b i ∈ F

def bin (U : Finset ℝ) (L : ℕ) (x : ℝ) := Grid.rank U x / L

theorem bin_mono (U : Finset ℝ) (L : ℕ) : Monotone (bin U L) :=
  fun _ _ h => Nat.div_le_div_right (rank_mono U h)

theorem same_bin {a d t : ℝ} (h : bin U L a = bin U L d) (ht : t ∈ Set.uIcc a d) :
    bin U L a = bin U L t := by
  rcases Set.mem_uIcc.mp ht with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact le_antisymm (bin_mono U L h₁) ((bin_mono U L h₂).trans_eq h.symm)
  exact le_antisymm (h.le.trans (bin_mono U L h₁)) (bin_mono U L h₂)

theorem zeros (u : Quad ℝ) {a : ℝ} (h : u.eval a ≠ 0) :
    ∃ F : Finset ℝ, F.card ≤ 2 ∧ ∀ t, u.eval t = 0 → t ∈ F := by
  by_cases he : ∃ x y, x ≠ y ∧ u.eval x = 0 ∧ u.eval y = 0
  · obtain ⟨x,y,hxy,hx,hy⟩ := he
    refine ⟨{x,y},card_le_two,fun t ht => ?_⟩
    by_contra hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    obtain ⟨ha,hb,hc⟩ := quadratic_vanish hxy (Ne.symm hn.1) (Ne.symm hn.2) hx hy ht
    exact h (by simp [Quad.eval,ha,hb,hc])
  by_cases hx : ∃ x, u.eval x = 0
  · obtain ⟨x,hx⟩ := hx
    exact ⟨{x},by simp,fun y hy => mem_singleton.mpr
      (by by_contra hn;exact he ⟨y,x,hn,hy,hx⟩)⟩
  exact ⟨∅,by simp,fun y hy => (hx ⟨y,hy⟩).elim⟩

def Curve (T : Finset α) (x z : α → ℝ) : Prop :=
  ∃ u v : Quad ℝ, ∀ i ∈ T, QuadraticSample u v (x i,z i)

theorem Curve.cover (hr : Curve T x z) (hn : ∀ w, ∃ i ∈ T, z i ≠ w) (U : Finset ℝ)
    (L : ℕ) : Covered T (fun i => bin U L (x i)) z 4 := by
  obtain ⟨u,v,h⟩ := hr
  intro w
  obtain ⟨k,hk,hk'⟩ := hn w
  let q : Quad ℝ := ⟨u.a-w*v.a,u.b-w*v.b,u.c-w*v.c⟩
  have he (i) (hi : i ∈ T) : q.eval (x i) = (z i-w)*v.eval (x i) := by
    have ht : z i * v.eval (x i) = u.eval (x i) := (h i hi).2
    unfold q
    simp only [Quad.eval] at ht ⊢
    linear_combination -ht
  have hv : v.eval (x k) ≠ 0 := (h k hk).1
  obtain ⟨A,hA,hA'⟩ := zeros v hv
  obtain ⟨B,hB,hB'⟩ := zeros q (by rw [he k hk];exact mul_ne_zero (sub_ne_zero.mpr hk') hv)
  refine ⟨(A ∪ B).image (bin U L),card_image_le.trans
    ((card_union_le ..).trans (by omega)),?_⟩
  intro i hi j hj hc ha hb
  let f (t : ℝ) := q.eval t * v.eval t
  have hf : Continuous f := by unfold f Quad.eval;fun_prop
  have hs (i) (hi : i ∈ T) : f (x i) = (z i-w)*(v.eval (x i))^2 := by
    unfold f;rw [he i hi];ring
  have hf₁ : f (x i) ≤ 0 := by
    rw [hs i hi];exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (sq_nonneg _)
  have hf₂ : 0 ≤ f (x j) := by
    rw [hs j hj];exact mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg _)
  obtain ⟨t,ht,hz⟩ := intermediate_value_uIcc (a := x i) (b := x j) hf.continuousOn
    (Set.mem_uIcc.mpr (Or.inl ⟨hf₁,hf₂⟩))
  exact mem_image.mpr ⟨t,mem_union.mpr ((mul_eq_zero.mp hz).symm.imp (hA' t) (hB' t)),
    (same_bin hc ht).symm⟩

theorem identity (T : Finset α) (z : α → ℝ) (U : Finset ℝ) (L : ℕ) :
    Covered T (fun i => bin U L (z i)) z 1 := by
  intro w
  refine ⟨{bin U L w},by simp,fun i _ j _ he hl hu => ?_⟩
  exact mem_singleton.mpr (same_bin he (Set.mem_uIcc.mpr (Or.inl ⟨hl,hu⟩)))

end Strips

end Directions
