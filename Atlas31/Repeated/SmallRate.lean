/-
Few Directions Project. Apache-2.0.
Adapted from the project's CentrexRate and CentrexRatioGap proofs.
-/
module

public import Critical31.Spokes.CentrexRepeated

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

/-- Local version of the CentrexRate hypotheses from three rays onwards. -/
structure SmallRate (C : IndexedSpokes) (q : ℝ) : Prop where
  size : 3 ≤ C.s
  symm : C.T = 1
  many : ∀ i : ℤ, 1 < C.d i
  powers : ∀ i : ℤ, PowerList (C.A i) q

namespace SmallRate

variable {C : IndexedSpokes} {q : ℝ} (L : C.SmallRate q)
include L

theorem grow : 1 < q := (L.powers 0).grow
theorem pos : 0 < q := zero_lt_one.trans L.grow

def r (L : C.SmallRate q) (i : ℤ) : ℝ := (C.triple L.size i).r
def a (L : C.SmallRate q) (i : ℤ) : ℝ := (C.triple L.size i).a
def t (L : C.SmallRate q) (i : ℤ) : ℝ := L.a i * C.M (i+1)
def u (L : C.SmallRate q) (i : ℤ) : ℝ := L.t i / L.r i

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

theorem cross_pos (hs : 4 ≤ C.s) (i : ℤ) : 1 < L.t i * L.u (i+1) := by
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


theorem in_gap (i : ℤ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : code (u • C.p i + v • C.p (i+1)) ∈ C.D) : QPower q (u/v) := by
  obtain ⟨a,ha,b,hb,he⟩ := C.gap_ratio i hu hv h
  obtain ⟨m,_,rfl⟩ := (L.powers _).repr ha
  obtain ⟨n,_,rfl⟩ := (L.powers _).repr hb
  rw [he]
  exact (QPower.pow _ _).div (QPower.pow _ _) (C.pos hb)

theorem cross_direction (i : ℤ) {z : ℝ} (hz : z ∈ C.A (i+2)) :
    code (((L.r i*z+1-L.t i*L.u (i+1))*L.r (i+1)) • C.p (i+2) +
        L.t i • C.p (i+2+1)) ∈ C.D := by
  have hd := L.sym_diff i (i+2) (by omega) (by have := L.size;omega) (C.one _) hz
  rw [one_smul,←code_smul _ (mul_pos (L.rp i) (L.rp (i+1))).ne'] at hd
  have he : (L.r i*L.r (i+1)) • (z • C.p (i+2)-C.p i) =
      ((L.r i*z+1-L.t i*L.u (i+1))*L.r (i+1)) • C.p (i+2) +
        L.t i • C.p (i+2+1) := by
    have hq : (L.r i*z+1-L.t i*L.u (i+1))*L.r (i+1) =
        (L.r i*z+1)*L.r (i+1) - L.t i*L.t (i+1) := by
      rw [u,sub_mul,mul_assoc,div_mul_cancel₀ _ (L.rp _).ne']
    rw [hq,show i+2+1=i+1+2 by omega,L.recurrence (i+1),show i+1+1=i+2 by omega,
      L.recurrence i]
    module
  rwa [he] at hd

theorem cross_gap (hfour : 4 ≤ C.s) (i : ℤ) {m : ℕ} (hz : q^(m+1) ∈ C.A (i+2))
    (hr : QPower q (L.r i)) (hs : QPower q (L.r (i+1))) (ht : QPower q (L.t i)) :
    L.r i * q^m * (q-1) + 1 ≤ L.t i * L.u (i+1) := by
  by_contra! h
  let a := L.r i*q^(m+1)+1-L.t i*L.u (i+1)
  have hl : L.r i*q^m < a := by unfold a;rw [pow_succ];linarith
  have hu : a < L.r i*q^m*q := by unfold a;rw [pow_succ];linarith [L.cross_pos hfour i]
  have hp := mul_pos (L.rp i) (pow_pos L.pos m)
  have hv := L.in_gap (i+2) (mul_pos (hp.trans hl) (L.rp _)) (L.tp i) (L.cross_direction i hz)
  have he : QPower q a := by
    have hm : a = a * L.r (i+1) / L.t i * L.t i / L.r (i+1) := by
      rw [div_mul_cancel₀ _ (L.tp i).ne',mul_div_cancel_right₀ _ (L.rp _).ne']
    exact hm.symm ▸ ((hv.mul ht).div hs (L.rp _))
  exact (hr.mul (QPower.pow _ _)).gap he L.grow hl hu

end SmallRate

end IndexedSpokes

end Directions.Critical
