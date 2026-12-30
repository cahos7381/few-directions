module

public import Addenda.Asymptotics.Anti28Conic

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


variable {ι : Type*} {r : ℕ} {p : ι → V} {E : Finset ι}

theorem Form.prod {f : ι → V → ℝ} (h : ∀ i∈E, Form 1 (f i)) :
    Form E.card (fun Y => ∏ i∈E, f i Y) := by
  induction E using Finset.induction_on with
  | empty => simpa using Form.constant 1
  | @insert i A hi ih =>
    have hh := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [card_insert_of_notMem hi]
    simpa only [prod_insert hi,mul_comm] using hh.mul (h i (mem_insert_self ..))

theorem Form.pow {f : V → ℝ} (h : Form 1 f) (r : ℕ) :
    Form r (fun Y => f Y ^ r) := by
  induction r with
  | zero => simpa using Form.constant 1
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem tri.form (x z : V) : Form 1 (fun y => tri x y z) := by
  have h : Form 1 (tri x z) :=
    (((Form.coord 0).smul _).add ((Form.coord 1).smul _)).add ((Form.coord 2).smul _)
  simpa only [neg_one_mul,←tri.swap x] using h.smul (-1)

namespace Param

def polarize (X Y : V) := X 2 * Y 0 + X 0 * Y 2 - (2*X 1)*Y 1

def edge (X Y : V) := X 0 * Y 1 - X 1 * Y 0

def build (p : ι → V) (E : Finset ι) (k : ℕ) (i : ι) (Y : V) : ℝ :=
  if i∈E then 0 else
    polarize (p i) Y * (∏ j ∈ E, tri (p i) Y (p j)) * edge (p i) Y ^ k

theorem build.form (p : ι → V) (E : Finset ι) (k : ℕ) (i : ι) :
    Form (1+E.card+k) (build p E k i) := by
  change Form (1+E.card+k) (fun Y => build p E k i Y)
  by_cases hi : i∈E
  · simpa only [build,ite_eq_left hi] using Form.zero (1+E.card+k)
  have hp : Form 1 (polarize (p i)) :=
    (((Form.coord 0).smul _).add ((Form.coord 2).smul _)).sub ((Form.coord 1).smul _)
  have he : Form 1 (edge (p i)) :=
    ((Form.coord 1).smul _).sub ((Form.coord 0).smul _)
  have hf := Form.prod (E:=E) (f:=fun j Y => tri (p i) Y (p j))
    (fun j _ => tri.form _ _)
  simp only [build,ite_eq_right hi]
  exact (hp.mul hf).mul (he.pow k)

theorem build.shift (h : ∀ i, i ∉ E → ¬Outside (p i)) (k : ℕ) (i : ι) (Y : V) (c : ℝ) :
    build p E k i (Y+c • p i) = build p E k i Y := by
  by_cases hi : i∈E
  · simp [build,hi]
  have hc : p i 0 * p i 2 = p i 1 * p i 1 := not_not.mp (h _ hi)
  have hc' : polarize (p i) (Y+c • p i) = polarize (p i) Y := by
    calc
      _ = polarize (p i) Y + 2*c*(p i 0 * p i 2 - p i 1*p i 1) := by
        simp [polarize]; ring
      _ = _ := by rw [hc,sub_self,mul_zero,add_zero]
  have he : edge (p i) (Y+c • p i) = edge (p i) Y := by simp [edge]; ring
  have ht (j : ι) : tri (p i) (Y+c • p i) (p j) = tri (p i) Y (p j) := by
    simp [tri]; ring
  simp only [build,hc',he,ht]

theorem build.out_zero {j : ι} (hj : j∈E) (k : ℕ) (i : ι) :
    build p E k i (p j) = 0 := by
  have hp : (∏ l ∈ E, tri (p i) (p j) (p l)) = 0 :=
    prod_eq_zero hj (tri.zero ..)
  simp [build,hp]

theorem build.swap (p : ι → V) (E : Finset ι) (k : ℕ) (i j : ι) :
    build p E k i (p j) = -(-1:ℝ)^(1+E.card+k) * build p E k j (p i) := by
  by_cases hi : i∈E
  · rw [build.out_zero hi]; simp [build,hi]
  by_cases hj : j∈E
  · rw [build.out_zero hj]; simp [build,hj]
  have he : edge (p i) (p j) = (-1:ℝ) * edge (p j) (p i) := by unfold edge; ring
  have ha : polarize (p i) (p j) = polarize (p j) (p i) := by unfold polarize; ring
  have ht (l : ι) : tri (p i) (p j) (p l) = (-1:ℝ)*tri (p j) (p i) (p l) := by
    unfold tri; ring
  simp only [build,ite_eq_right hi,ite_eq_right hj,he,ha,ht,prod_mul_distrib,prod_const,mul_pow,pow_add]
  ring

theorem build.rows (h : ∀ i, i ∉ E → ¬Outside (p i)) (k : ℕ) :
    Rows p (1+E.card+k) (build p E k) :=
  ⟨build.form p E k,build.shift h k,build.swap p E k⟩

theorem construct (hg : NoThree p) (he : ∀ i, i∈E ↔ Outside (p i))
    (hr : E.card < r) {i j : ι} {s t : ℝ} (hi : p i = point s)
    (hj : p j = point t) (hst : s≠t) : HasRows p r := by
  have hi' : i ∉ E := fun h => not_outside s (hi ▸ (he i).mp h)
  have hj' : j ∉ E := fun h => not_outside t (hj ▸ (he j).mp h)
  have hij : i≠j := by
    intro hij
    rw [hij,hj] at hi
    exact hst (congrFun hi.symm 1)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1+E.card ≤ r by omega)
  rw [hk]
  refine ⟨build p E k,build.rows (fun l hl => fun h => hl ((he _).mpr h)) k,i,p j,?_⟩
  have h₁ : polarize (p i) (p j) = (s-t)^2 := by rw [hi,hj]; simp [polarize,point]; ring
  have h₂ : edge (p i) (p j) = t-s := by rw [hi,hj]; simp [edge,point]
  rw [build,ite_eq_right hi',h₁,h₂]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hst)) ?_)
    (pow_ne_zero k (sub_ne_zero.mpr hst.symm))
  exact prod_ne_zero_iff.mpr fun l hl =>
    hg _ _ _ hij (fun h => hi' (h ▸ hl)) (fun h => hj' (h ▸ hl))

/-- Exact equivalence in the presence of 2r+3 points on the reference conic. -/
theorem rows_iff (hg : NoThree p) (he : ∀ i, i∈E ↔ Outside (p i)) (hr : 1 ≤ r)
    {S : Finset ℝ} (hS : 2*r+2 < S.card) (j : ℝ → ι)
    (hj : ∀ s∈S, p (j s) = point s) : HasRows p r ↔ E.card < r := by
  refine ⟨fun h => few_outside hg hr h hS j hj (fun i => (he i).mp),?_⟩
  intro h
  obtain ⟨s,t,hs,ht,hst⟩ := one_lt_card_iff.mp (show 1 < S.card by omega)
  exact construct hg he h (hj s hs) (hj t ht) hst

end Param
end Directions.Anti

