/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Invariant.MomentInteger
public import Atlas31.Models.AtlasAcceptance

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Atlas

namespace Moment

/-! Express the determinant moment using a list containing one point of each
opposite pair. The cardinality hypothesis rules out collisions in the list. -/

def half (q : Spec) := q.2.flatten.map (V.eval q.1)
def full (q : Spec) := (0:ℂ) :: (half q ++ (half q).map Neg.neg)

theorem full_finset (q : Spec) : (full q).toFinset = model q := by
  rw [full,List.toFinset_cons,List.toFinset_append,List.toFinset_map]
  rfl

theorem full_nodup {q : Spec} (hq : q ∈ specs) : (full q).Nodup := by
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (full q : Multiset ℂ))).mp
  change (full q).toFinset.card = (full q).length
  rw [full_finset,(specs_valid q hq).2.2]
  simp only [full,half,List.length_cons,List.length_append,List.length_map]
  omega

theorem evenSum {q : Spec} (hq : q ∈ specs) (f : ℂ → ℝ)
    (hz : f 0 = 0) (he : ∀ z, f (-z) = f z) :
    ∑ z ∈ model q, f z = 2*(q.2.flatten.map fun p => f (p.eval q.1)).sum := by
  rw [←full_finset,List.sum_toFinset _ (full_nodup hq)]
  simp only [full,List.map_cons,List.sum_cons,hz,zero_add,List.map_append,List.sum_append,
    List.map_map,Function.comp_def,he,half,two_mul]

def irow (q : Spec) (p : V) : Z :=
  Z.total (fun u => (gram q.1 p u).sq q.1) q.2.flatten

def num (q : Spec) : Z := Z.total (fun p => (irow q p).sq q.1) q.2.flatten
def den (q : Spec) : Z := (Z.sq q.1 (Z.total (irow q) q.2.flatten)).times 2

variable {q : Spec}

theorem irow_val (hq : q ∈ specs) (hg : q.2.flatten.all scaleOK = true)
    {p : V} (hp : p ∈ q.2.flatten) :
    (irow q p).value q.1 = 405000*row (model q) (p.eval q.1) := by
  have hg' := List.all_eq_true.mp hg
  unfold irow row
  rw [Z.total_val,evenSum hq (fun z => det (p.eval q.1) z ^ 2)
    (by simp [det]) (by intro z; rw [det_neg_right,neg_sq])]
  rw [← mul_assoc]
  suffices h : ∀ L : List V, (∀ y ∈ L, scaleOK y = true) →
      (L.map (fun z => ((gram q.1 p z).sq q.1).value q.1)).sum =
      405000*2*(L.map (fun z => det (p.eval q.1) (z.eval q.1) ^ 2)).sum from h _ hg'
  intro L h
  induction L with
  | nil => simp
  | cons y L ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    rw [Z.sq_val,gram_val _ (hg' p hp) (h y (List.mem_cons_self ..))]
    ring

theorem sum_scale {A : Type} {L : List A} (f g : A → ℝ) (c : ℝ)
    (h : ∀ x ∈ L, f x = c*g x) :
    (L.map f).sum = c * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,mul_add,
      h x (List.mem_cons_self ..),ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

theorem row_zero (P : Finset ℂ) : row P 0 = 0 := by simp [row,det]
theorem row_even (P : Finset ℂ) (x : ℂ) : row P (-x) = row P x := by
  simp only [row,det_neg_left,neg_sq]

theorem score_fraction (hq : q ∈ specs) (hg : q.2.flatten.all scaleOK = true) :
    score (model q) = (num q).value q.1 / (den q).value q.1 := by
  unfold score num den
  rw [evenSum hq (row _) (row_zero _) (row_even _),
    evenSum hq (fun x => row _ x ^ 2) (by rw [row_zero];norm_num)
      (by intro x;rw [row_even])]
  rw [Z.times_val,Z.sq_val,Z.total_val,Z.total_val]
  have h {p : V} (hp : p ∈ q.2.flatten) := irow_val hq hg hp
  rw [sum_scale (fun x => (irow q x).value q.1) (fun p : V => row (model q) (p.eval q.1))
       405000 (L := q.2.flatten) (fun _ hp => h hp)]
  rw [sum_scale (fun x => ((irow q x).sq q.1).value q.1)
      (fun p : V => row (model q) (p.eval q.1) ^ 2) (405000^2) (L := q.2.flatten)
      (by intro x hx;rw [Z.sq_val,h hx,mul_pow])]
  push_cast
  simp only [mul_pow,div_eq_mul_inv,mul_inv_rev]
  ring

end Moment

end Atlas

end Directions.Critical
