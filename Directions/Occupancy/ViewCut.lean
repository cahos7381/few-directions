module

public import Directions.Occupancy.HullExtract
public import Directions.Occupancy.GridJoin

/-!
# Crossing a line from a convex polygon, with an unrestricted observer
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid

variable {S P : Finset ℂ} {i j k L : ℕ} {a b c d p x y : ℂ}

structure Form where
  u : ℝ
  v : ℝ
  w : ℝ

def Form.eval (f : Form) (p : ℂ) := f.u*p.re+f.v*p.im+f.w

def Form.neg (f : Form) : Form := ⟨-f.u,-f.v,-f.w⟩

theorem Form.neg_eval (f : Form) (x : ℂ) : f.neg.eval x = -f.eval x := by
  simp only [neg,eval]; ring

theorem Form.alternate (f : Form) (ha : f.eval a < 0) (hb : 0 < f.eval b)
    (hc : f.eval c < 0) (hd : 0 < f.eval d) (h₁ : 0 < turn a b c) (h₂ : 0 < turn a b d)
    (h₃ : 0 < turn a c d) (h₄ : 0 < turn b c d) : False := by
  have he : f.eval a*turn b c d + f.eval c*turn a b d =
      f.eval b*turn a c d + f.eval d*turn a b c := by
    simp only [eval,turn,det,sub_re,sub_im]; ring
  exact (add_neg (mul_neg_of_neg_of_pos ha h₄) (mul_neg_of_neg_of_pos hc h₂)).not_ge
    (he.symm ▸ (add_pos (mul_pos hb h₃) (mul_pos hd h₁)).le)

variable (g : Polygon S)

abbrev rise (f : Form) (i : ℕ) := f.eval (g.v i) < 0 ∧ 0 < f.eval (g.v (i+1))

def cuts (f : Form) := (range (S.card-1)).filter (fun i => rise g f i ∨ rise g f.neg i)

theorem rise_one (f : Form) (h : i < j) (hj : j+1 < S.card)
    (ha : rise g f i) (hb : rise g f j) : False := by
  have hn : i+1 < j := by
    have : i+1 ≠ j := by rintro rfl;exact ha.2.not_ge hb.1.le
    omega
  exact f.alternate ha.1 ha.2 hb.1 hb.2 (g.oriented _ _ _ (by omega) hn (by omega))
    (g.oriented _ _ _ (by omega) (by omega) hj)
    (g.oriented _ _ _ h (by omega) hj) (g.oriented _ _ _ hn (by omega) hj)

theorem two (f : Form) : (cuts g f).card ≤ 2 := by
  have h (q : Form) : ((range (S.card-1)).filter (rise g q)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    simp only [mem_filter,mem_range] at hi hj
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl|hl
    · exact rise_one g q hl (by omega) hi.2 hj.2
    exact rise_one g q hl (by omega) hj.2 hi.2
  rw [cuts,filter_or]
  exact (card_union_le ..).trans (Nat.add_le_add (h _) (h _))

variable {D : Finset ℝ}

theorem threshold (D : Finset ℝ) (j : ℕ) :
    ∃ w : ℝ, ∀ x ∈ D, ∀ y ∈ D, rank D x < j → j ≤ rank D y → x < w ∧ w < y := by
  let A := D.filter (fun x => rank D x < j)
  let B := D.filter (fun x => j ≤ rank D x)
  by_cases h : A.Nonempty ∧ B.Nonempty
  · obtain ⟨a,ha,hmax⟩ := A.exists_max_image id h.1
    obtain ⟨b,hb,hmin⟩ := B.exists_min_image id h.2
    have hab : a < b := by
      by_contra! hn
      exact (mem_filter.mp ha).2.not_ge ((mem_filter.mp hb).2.trans (rank_mono D hn))
    obtain ⟨w,h₁,h₂⟩ := exists_between hab
    exact ⟨w,fun x hx y hy h₃ h₄ =>
      ⟨lt_of_le_of_lt (hmax x (mem_filter.mpr ⟨hx,h₃⟩)) h₁,
       lt_of_lt_of_le h₂ (hmin y (mem_filter.mpr ⟨hy,h₄⟩))⟩⟩
  exact ⟨0,fun x hx y hy h₁ h₂ => (h ⟨⟨x,mem_filter.mpr ⟨hx,h₁⟩⟩,
    ⟨y,mem_filter.mpr ⟨hy,h₂⟩⟩⟩).elim⟩

theorem separators (D : Finset ℝ) (hL : 0 < L) :
    ∃ W : Finset ℝ, W.card ≤ D.card/L ∧ ∀ x ∈ D, ∀ y ∈ D,
    rank D x/L < rank D y/L → ∃ w ∈ W, x < w ∧ w < y := by
  choose f hf using threshold D
  refine ⟨(range (D.card/L)).image (fun j => f ((j+1)*L)),
    card_image_le.trans (card_range ..).le,?_⟩
  intro x hx y hy h
  have h' : rank D x/L < D.card/L := h.trans_le (Nat.div_le_div_right (rank_lt hy).le)
  refine ⟨_,mem_image_of_mem (fun j => f ((j+1)*L)) (mem_range.mpr h'),
    hf _ x hx y hy ?_ ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self _)
  exact (Nat.le_div_iff_mul_le hL).mp h

def vertical (p : ℂ) : Form := ⟨1,0,-p.re⟩

def pencil (p : ℂ) (w : ℝ) : Form := ⟨-w,1,w*p.re-p.im⟩

theorem vertical_at (p x : ℂ) : (vertical p).eval x = x.re-p.re := by
  simp only [vertical,Form.eval];ring

theorem pencil_at (h : p.re ≠ x.re) (w : ℝ) :
    (pencil p w).eval x = (x.re-p.re)*(slope p x-w) := by
  rw [ratio h]
  have hn := sub_ne_zero.mpr h.symm
  field_simp
  simp only [pencil,Form.eval]
  ring

theorem mem_cuts (f : Form) (hi : i+1 < S.card)
    (h : f.eval (g.v i) * f.eval (g.v (i+1)) < 0) : i ∈ cuts g f := by
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  rcases mul_neg_iff.mp h with h|h
  · exact Or.inr (by simp only [rise,Form.neg_eval,neg_neg_iff_pos,neg_pos];exact h)
  exact Or.inl h

theorem separate (hi : i+1 < S.card) (ha : p.re ≠ (g.v i).re)
    (hb : p.re ≠ (g.v (i+1)).re) {w : ℝ}
    (hw : (slope p (g.v i)-w)*(slope p (g.v (i+1))-w) < 0) :
    i ∈ cuts g (vertical p) ∪ cuts g (pencil p w) := by
  refine mem_union.mpr ?_
  rcases lt_or_gt_of_ne (mul_ne_zero (sub_ne_zero.mpr ha.symm) (sub_ne_zero.mpr hb.symm)) with h|h
  · exact Or.inl (mem_cuts g _ hi (by rw [vertical_at,vertical_at];exact h))
  right
  apply mem_cuts g _ hi
  rw [pencil_at ha,pencil_at hb,mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg h hw

theorem borders (D : Finset ℝ) (hL : 0 < L) (p : ℂ) :
    ∃ J : Finset ℕ, J.card ≤ 2+D.card/L*2 ∧ ∀ i, i+1 < S.card →
      p.re ≠ (g.v i).re → p.re ≠ (g.v (i+1)).re →
      slope p (g.v i) ∈ D → slope p (g.v (i+1)) ∈ D → i ∉ J →
      rank D (slope p (g.v i))/L = rank D (slope p (g.v (i+1)))/L := by
  obtain ⟨W,hW,hw⟩ := separators D hL
  refine ⟨cuts g (vertical p) ∪ W.biUnion (fun w => cuts g (pencil p w)),
    (card_union_le ..).trans (Nat.add_le_add (two g _)
      (card_biUnion_le.trans ((sum_le_card_nsmul W _ 2 (fun w _ => two g _)).trans
        (Nat.mul_le_mul_right _ hW)))),?_⟩
  intro i hi ha hb hx hy hn
  by_contra he
  apply hn
  have hs : ∃ w ∈ W, (slope p (g.v i)-w)*(slope p (g.v (i+1))-w) < 0 := by
    rcases lt_or_gt_of_ne he with h|h
    · obtain ⟨w,hm,h₁,h₂⟩ := hw _ hx _ hy h
      exact ⟨w,hm,mul_neg_of_neg_of_pos (sub_neg.mpr h₁) (sub_pos.mpr h₂)⟩
    obtain ⟨w,hm,h₁,h₂⟩ := hw _ hy _ hx h
    exact ⟨w,hm,mul_neg_of_pos_of_neg (sub_pos.mpr h₂) (sub_neg.mpr h₁)⟩
  obtain ⟨w,hm,h⟩ := hs
  exact mem_union.mpr ((mem_union.mp (separate g hi ha hb h)).imp_right fun hc =>
    mem_biUnion.mpr ⟨w,hm,hc⟩)

end Views

end Directions
