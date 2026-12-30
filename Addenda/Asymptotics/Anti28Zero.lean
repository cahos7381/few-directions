module

public import Addenda.Asymptotics.Anti28Secant

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


variable {r : ℕ} {q a b : V} {F : V → ℝ}

theorem Poly.finite_zeros {f : ℝ → ℝ} (hf : Poly r f) (hn : ∃ t, f t ≠ 0) :
    {t | f t = 0}.Finite := by
  obtain ⟨P,_,hP⟩ := hf
  have hp : P ≠ 0 := by
    obtain ⟨t,ht⟩ := hn
    intro he
    exact ht (by rw [← hP,he,Polynomial.eval_zero])
  exact (Polynomial.finite_setOfPred_isRoot hp).subset
    (fun t ht => (hP t).trans ht)

def tri (u v w : V) : ℝ :=
  (u 1*v 2-u 2*v 1)*w 0 + (u 2*v 0-u 0*v 2)*w 1 + (u 0*v 1-u 1*v 0)*w 2

theorem cramer (q a b y : V) :
    tri q a b • y = tri y a b • q + tri q y b • a + tri q a y • b := by
  funext i
  fin_cases i <;> simp [tri] <;> ring

theorem pencil_line (hf : Form r F) (a b : V) :
    Poly r (fun t : ℝ => F (a + t • b)) := by
  have h : ∀ i, Poly 1 (fun t : ℝ => (a + t • b) i) :=
    fun i => (Poly.const _ _).add (Poly.id.mul_const _)
  simpa only [Nat.mul_one] using hf.poly h

theorem Pencil.chart (hf : Pencil q r F) (hd : tri q a b ≠ 0)
    (hz : ∀ t : ℝ, F (a+t • b) = 0) (Y : V) : F Y = 0 := by
  have h (x y : ℝ) : F (x • a + y • b) = 0 := by
    have hl : Poly r (fun t : ℝ => F (t • a + y • b)) := by
      simpa only [add_comm] using pencil_line hf.form (y • b) a
    refine hl.cancel Poly.id ⟨1,one_ne_zero⟩ ?_ x
    intro t
    by_cases ht : t=0
    · simp [ht]
    have he : t • a + y • b = t • (a + (y/t) • b) := by
      rw [smul_add,smul_smul,mul_div_cancel₀ _ ht]
    rw [he,hf.form.homogeneous,hz,mul_zero,zero_mul]
  have hu : tri q a b ^ r * F Y = 0 := by
    rw [← hf.form.homogeneous,cramer q a b Y,add_assoc,add_comm,hf.shift,h]
  exact (mul_eq_zero.mp hu).resolve_left (pow_ne_zero _ hd)

namespace Param

theorem line_finite (q a : V) (hne : ∃ b, tri q a b ≠ 0) :
    {s | tri q a (point s) = 0}.Finite := by
  have hf : Form 1 (tri q a) :=
    (((Form.coord 0).smul _).add ((Form.coord 1).smul _)).add ((Form.coord 2).smul _)
  apply (point_poly hf).finite_zeros
  by_contra! hh
  obtain ⟨b,hb⟩ := hne
  apply hb
  calc
    _ = (b 0-b 2)*tri q a (point 0) + ((b 2+b 1)/2)*tri q a (point 1) +
            ((b 2-b 1)/2)*tri q a (point (-1)) := by simp [tri,point]; ring
    _ = 0 := by rw [hh,hh,hh]; ring

theorem zero_chart (hf : Pencil q r F) (hd : tri q a b ≠ 0)
    (hz : ∀ s : ℝ, F (point s) = 0) (Y : V) : F Y = 0 := by
  apply hf.chart hd
  intro x
  by_contra hx
  let R : Set ℝ := {t : ℝ | F (a+t • b) = 0}
  have hR : R.Finite := (pencil_line hf.form a b).finite_zeros ⟨x,hx⟩
  have h₁ : {s | tri q b (point s)=0}.Finite := by
    apply line_finite
    refine ⟨a,?_⟩
    rw [show tri q b a = -tri q a b by unfold tri; ring]
    exact neg_ne_zero.mpr hd
  have h₂ : (⋃ t ∈ R, {s | tri q (a+t • b) (point s)=0}).Finite := by
    refine hR.biUnion (fun t _ => line_finite _ _ ⟨b,?_⟩)
    rw [show tri q (a+t • b) b = tri q a b by simp [tri]; ring]
    exact hd
  apply (Set.infinite_univ (α:=ℝ)).not_finite
  apply (h₁.union h₂).subset
  intro s _
  by_cases he : tri q b (point s)=0
  · exact Or.inl he
  right
  let D := tri q (point s) b
  let N := tri q a (point s)
  have hD : D ≠ 0 := by
    rw [show D = -tri q b (point s) by unfold D tri; ring]
    exact neg_ne_zero.mpr he
  refine Set.mem_iUnion₂.mpr ⟨N/D,?_,?_⟩
  · change F (a+(N/D) • b) = 0
    have ht : D^r * F (a+(N/D) • b) = 0 := by
      calc
        _ = F (D • a + N • b) := by
          rw [← hf.form.homogeneous,smul_add,smul_smul,mul_div_cancel₀ _ hD]
        _ = F (tri q a b • point s) := by
          rw [cramer q a b (point s),add_assoc,add_comm (tri (point s) a b • q),hf.shift]
        _ = 0 := by rw [hf.form.homogeneous,hz,mul_zero]
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ hD)
  change tri q (a+(N/D) • b) (point s)=0
  calc
    _ = N - (N/D)*D := by
      generalize N/D=t
      simp [N,D,tri]
      ring
    _ = 0 := by rw [div_mul_cancel₀ _ hD,sub_self]

theorem Outside.zero (ho : Outside q) (hf : Pencil q r F)
    (hz : ∀ s : ℝ, F (point s) = 0) (Y : V) : F Y = 0 := by
  by_cases h : q 0 = 0
  · have h₁ : q 1 ≠ 0 := by
      intro h₁
      exact ho (by simp [h,h₁])
    have he : tri q ![0,0,1] ![1,0,0] ≠ 0 := by simpa [tri] using h₁
    exact zero_chart hf he hz Y
  have he : tri q ![0,1,0] ![0,0,1] ≠ 0 := by simpa [tri] using h
  exact zero_chart hf he hz Y

/-- N ≥ 2r+3 samples on a parametrized conic suffice to annihilate all
outside rows. This gives a finite test without any direction-count hypothesis. -/
theorem Template.outside_zero {S : Finset ℝ} {T : ℝ → V → ℝ}
    (h : Template S r T) (hS : 2*r+2 < S.card)
    (ho : Outside q) (hf : Pencil q r F)
    (he : ∀ s ∈ S, T s q = -(-1:ℝ)^r * F (point s)) (Y : V) : F Y = 0 := by
  obtain ⟨U,hu⟩ := h.extend hS
  exact ho.zero hf (hu.on_secant (by omega) h ho hf he) Y

end Param
end Directions.Anti

