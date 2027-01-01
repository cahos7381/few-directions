/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexPlain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

/-- Uniform hypotheses remaining in the all-multiple, symmetric branch. -/
structure Rate (C : IndexedSpokes) (q : ℝ) : Prop where
  large : 6 ≤ C.s
  symm : C.T = 1
  many : ∀ i : ℤ, 1 < C.d i
  powers : ∀ i : ℤ, PowerList (C.A i) q

namespace Rate

variable {C : IndexedSpokes} {q : ℝ} (L : C.Rate q)
include L

theorem size : 3 ≤ C.s := le_trans (by decide : 3 ≤ 6) L.large
theorem grow : 1 < q := (L.powers 0).grow
theorem pos : 0 < q := zero_lt_one.trans L.grow

def r (L : C.Rate q) (i : ℤ) : ℝ := (C.triple L.size i).r
def a (L : C.Rate q) (i : ℤ) : ℝ := (C.triple L.size i).a
def t (L : C.Rate q) (i : ℤ) : ℝ := L.a i * C.M (i+1)
def u (L : C.Rate q) (i : ℤ) : ℝ := L.t i / L.r i

theorem layer (i : ℤ) : (C.triple L.size i).Layer q :=
  C.layers L.size L.many L.powers i

theorem width (i : ℤ) : C.d i ≤ 4 := ((L.layer i).card_bound L.symm).1

theorem rp (i : ℤ) : 0 < L.r i := (C.triple L.size i).pr
theorem ap (i : ℤ) : 0 < L.a i := (C.triple L.size i).pa
theorem tp (i : ℤ) : 0 < L.t i := mul_pos (L.ap _) (C.M_pos _)
theorem up (i : ℤ) : 0 < L.u i := div_pos (L.tp _) (L.rp _)

theorem maximum (i : ℤ) : C.M i = q^(C.d i - 1) := (L.powers i).top _

theorem recurrence (i : ℤ) :
    C.p (i+2) = (-L.r i) • C.p i + L.t i • C.p (i+1) := by
  rw [t,←smul_smul]
  exact (C.triple L.size i).eq

theorem cross_pos (i : ℤ) : 1 < L.t i * L.u (i+1) := by
  have hs := L.large
  have hd := C.order i (i+1+2) (by omega) (by omega)
  rw [L.recurrence, show i+1+1=i+2 by omega, L.recurrence i] at hd
  simp only [det_add_right,det_smul_right,det_self,mul_zero,zero_add] at hd
  have hu : L.r (i+1) < L.t i*L.t (i+1) := by
    apply (mul_lt_mul_iff_of_pos_right (C.adj_pos i)).mp
    linarith
  rw [u,←mul_div_assoc,one_lt_div (L.rp _)]
  exact hu

theorem sym_sum (i j : ℤ) (hij : i < j) (hj : j < i+C.s)
    {u v : ℝ} (hu : u ∈ C.A i) (hv : v ∈ C.A j) :
    code (u • C.p i + v • C.p j) ∈ C.D := by
  rcases Int.even_or_odd (j-i) with h|h
  · simpa only [L.symm,one_smul] using (C.evenDir i j hij hj h _ hu _ hv).2.1
  · exact (C.oddDir i j hij hj h _ hu _ hv).1

theorem sym_diff (i j : ℤ) (hij : i < j) (hj : j < i+C.s)
    {u v : ℝ} (hu : u ∈ C.A i) (hv : v ∈ C.A j) :
    code (v • C.p j - u • C.p i) ∈ C.D := by
  rcases Int.even_or_odd (j-i) with h|h
  · rw [code_sub_swap]
    exact (C.evenDir i j hij hj h _ hu _ hv).1
  · simpa only [L.symm,one_smul] using (C.oddDir i j hij hj h _ hu _ hv).2.1

end Rate

end IndexedSpokes

end Directions.Critical
