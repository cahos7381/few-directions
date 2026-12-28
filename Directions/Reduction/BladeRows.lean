module

public import Directions.Reduction.JamisonStrictConic

/-!
# Signed linear restrictions give a two-anchor factorization
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Blade

open scoped Classical
open Wiring Jet Polynomial
variable {P A : Finset ℂ} {x y z p q a b : ℂ} {t c d u v : ℝ} {n m k : ℕ}
  {W : ℂ → ℝ[X]}


structure Agreement (P : Finset ℂ) (W : ℂ → ℝ[X]) : Prop where
  node : ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
    (W x).eval (slope x y) = -(W y).eval (slope x y)

/-- A signed family is nonzero at every node. -/
structure Signed (P : Finset ℂ) (W : ℂ → ℝ[X]) : Prop extends Agreement P W where
  nz : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (W x).eval (slope x y) ≠ 0

def LinearRows (P : Finset ℂ) (W : ℂ → ℝ[X]) :=
  ∀ x ∈ P, (W x).natDegree ≤ 1

theorem dual_diff (hp : Regular P) (hw : Agreement P W) (hd : LinearRows P W)
    (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    ∃ l : ℝ, W x + W y = C l * (track x - track y) := by
  have hy' : (-W y).natDegree ≤ 0 + 1 := by rw [natDegree_neg];exact hd _ hy
  obtain ⟨H,hH,h⟩ := difference (hp.re_ne hx hy hxy) (hd _ hx) hy'
    (by rw [eval_neg];exact hw.node x hx y hy hxy)
  refine ⟨H.coeff 0,?_⟩
  rw [← eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hH),mul_comm,← sub_neg_eq_add]
  exact h

def beam (W : ℂ → ℝ[X]) (a : ℂ) (c : ℝ) (x : ℂ) :=
  W a + C c * (track x - track a)

theorem at_right (h : W b + W a = C (-c) * (track b - track a)) :
    beam W a c b = -W b := by
  unfold beam
  rw [map_neg] at h
  linear_combination h

theorem split (hp : Regular P) (hw : Agreement P W) (hd : LinearRows P W)
    (ha : a ∈ P) (hb : b ∈ P) (h : beam W a c b = -W b)
    (hx : x ∈ P) (hxa : x ≠ a) (hxb : x ≠ b) :
    ∃ l r : ℝ, W x + beam W a c x = C l * (track x - track a) ∧
      W x - beam W a c x = C r * (track x - track b) := by
  obtain ⟨l,hl⟩ := dual_diff hp hw hd hx ha hxa
  obtain ⟨r,hr⟩ := dual_diff hp hw hd hx hb hxb
  refine ⟨l+c,r-c,?_,?_⟩
  · unfold beam
    rw [map_add]
    linear_combination hl
  · unfold beam at h ⊢
    rw [map_sub]
    linear_combination hr - h

def splitEq (W : ℂ → ℝ[X]) (a b : ℂ) (c k : ℝ) (x : ℂ) :=
  W x ^ 2 - beam W a c x ^ 2 = C k * ((track x - track a) * (track x - track b))

theorem identity (hl : W x + beam W a c x = C u * (track x - track a))
    (hr : W x - beam W a c x = C v * (track x - track b)) :
    splitEq W a b c (u*v) x := by
  unfold splitEq
  rw [sq_sub_sq,hl,hr,map_mul,mul_mul_mul_comm]

theorem same (hp : Regular P) (hw : Agreement P W) (ha : a ∈ P) (hb : b ∈ P)
    (hx : x ∈ P) (hxa : x ≠ a) (hxb : x ≠ b) (hy : y ∈ P) (hya : y ≠ a)
    (hyb : y ≠ b) (hxy : x ≠ y) (hx' : splitEq W a b c u x)
    (hy' : splitEq W a b c v y) : u = v := by
  have ht := (collision (hp.re_ne hx hy hxy) (t := slope x y)).mpr rfl
  have h1 := sub_ne_zero.mpr (distinct_at hp ha (mem_erase.mpr ⟨hxa,hx⟩)
    (mem_erase.mpr ⟨hya,hy⟩) hxy)
  have h2 := sub_ne_zero.mpr (distinct_at hp hb (mem_erase.mpr ⟨hxb,hx⟩)
    (mem_erase.mpr ⟨hyb,hy⟩) hxy)
  unfold splitEq beam at hx' hy'
  have h := congrArg (Polynomial.eval (slope x y)) hx'
  have h' := congrArg (Polynomial.eval (slope x y)) hy'
  simp only [eval_sub,eval_add,eval_pow,eval_mul,eval_C] at h h'
  rw [← ht] at h'
  rw [hw.node x hx y hy hxy,neg_sq] at h
  exact mul_right_cancel₀ (mul_ne_zero h1 h2) (h.symm.trans h')

def All (P : Finset ℂ) (W : ℂ → ℝ[X]) (a b : ℂ) (c k : ℝ) :=
  ∀ x ∈ P, x ≠ a → x ≠ b →
    ∃ l r : ℝ, W x + beam W a c x = C l * (track x - track a) ∧
      W x - beam W a c x = C r * (track x - track b) ∧ l*r=k

theorem factor (hp : Regular P) (hw : Agreement P W) (hd : LinearRows P W)
    (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) (hn : 3 ≤ P.card) :
    ∃ c k : ℝ, All P W a b c k := by
  obtain ⟨s,hs⟩ := dual_diff hp hw hd hb ha hab.symm
  let c := -s
  have h : beam W a c b = -W b := at_right (by simp only [c,neg_neg,hs])
  have hthr : ¬ P ⊆ {a,b} := by
    intro h
    have := card_le_card h
    rw [card_pair hab] at this
    omega
  obtain ⟨p,hp',hne⟩ := not_subset.mp hthr
  simp only [mem_insert,mem_singleton,not_or] at hne
  obtain ⟨l,r,hl,hr⟩ := split hp hw hd ha hb h hp' hne.1 hne.2
  refine ⟨c,l*r,?_⟩
  intro x hx hxa hxb
  by_cases he : x = p
  · subst x;exact ⟨l,r,hl,hr,rfl⟩
  obtain ⟨l',r',hl',hr'⟩ := split hp hw hd ha hb h hx hxa hxb
  exact ⟨l',r',hl',hr',same hp hw ha hb hx hxa hxb hp' hne.1 hne.2 he
    (identity hl' hr') (identity hl hr)⟩

end Blade

end Directions
