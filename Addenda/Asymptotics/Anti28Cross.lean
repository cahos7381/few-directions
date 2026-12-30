module

public import Addenda.Asymptotics.Anti28Minor

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


namespace Plane
open Polynomial

def Multiple (B : Polynomial ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ W : Polynomial ℝ, ∀ t, f t = B.eval t * W.eval t

namespace Multiple

variable {B : Polynomial ℝ} {f g : ℝ → ℝ}

theorem add (hf : Multiple B f) (hg : Multiple B g) :
    Multiple B (fun t => f t + g t) := by
  obtain ⟨U,hu⟩ := hf
  obtain ⟨W,hw⟩ := hg
  exact ⟨U+W,fun t => by simp only [hu,hw,eval_add,mul_add]⟩

theorem sub (hf : Multiple B f) (hg : Multiple B g) :
    Multiple B (fun t => f t - g t) := by
  obtain ⟨U,hu⟩ := hf
  obtain ⟨W,hw⟩ := hg
  exact ⟨U-W,fun t => by simp only [hu,hw,eval_sub,mul_sub]⟩

theorem congr (hf : Multiple B f) (he : ∀ t, f t = g t) : Multiple B g :=
  funext he ▸ hf

theorem mul (hf : Multiple B f) (P : Polynomial ℝ) :
    Multiple B (fun t => f t * P.eval t) := by
  obtain ⟨U,hu⟩ := hf
  exact ⟨U*P,fun t => by simp only [hu,eval_mul,mul_assoc]⟩

theorem sum {ι : Type*} {S : Finset ι} {F : ι → ℝ → ℝ}
    (h : ∀ i∈S, Multiple B (F i)) :
    Multiple B (fun t => ∑ i∈S, F i t) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S hi ih =>
    have h₁ := ih (fun j hj => h j (mem_insert_of_mem hj))
    simpa only [sum_insert hi] using (h i (mem_insert_self ..)).add h₁

theorem of_line {A : Ring3} {x e : V} {F : V → ℝ}
    (hb : ∀ t, B.eval t = MvPolynomial.eval (x+t • e) A)
    (hf : ∃ D : Ring3, ∀ y, F y = MvPolynomial.eval y A * MvPolynomial.eval y D) :
    Multiple B (fun t => F (x+t • e)) := by
  obtain ⟨D,hD⟩ := hf
  obtain ⟨W,hW⟩ := univariate D x e
  exact ⟨W,fun t => by simp only [hD,hb,hW]⟩

theorem dvd {P : Polynomial ℝ} (hf : Multiple B f)
    (he : ∀ t, f t = P.eval t) : B ∣ P := by
  obtain ⟨U,hu⟩ := hf
  exact ⟨U,Polynomial.funext fun t => by rw [← he,hu,eval_mul]⟩

end Multiple

variable {ι : Type*} [Fintype ι] {p : ι → V} {S : Finset ι} {T L : ι → V → ℝ}
variable {r d : ℕ} {A : Ring3} {P Q : V → Polynomial ℝ} {x e : V}
variable {B : Polynomial ℝ}

theorem cross_expansion (hp : (P x).natDegree<d) (hq : (Q x).natDegree<d) (u v : ℝ) :
    (P x).eval u * (Q x).eval v - (P x).eval v * (Q x).eval u =
      ∑ i∈range d, ∑ j∈range d, minor P Q i j x * (u^i * v^j) := by
  rw [eval_eq_sum_range' hp,eval_eq_sum_range' hp,eval_eq_sum_range' hq,
    eval_eq_sum_range' hq,mul_comm (∑ i∈range d, (P x).coeff i * v^i)]
  rw [sum_mul,sum_mul]
  simp only [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold minor
  ring

theorem Reduced.cross (h : Reduced p T L A e r d P Q)
    (hd : Dense p S A d (3*r-1)) (hu : d≤r+1)
    (hb : ∀ t, B.eval t = MvPolynomial.eval (x+t • e) A)
    (hx : MvPolynomial.eval x A = 0) (hy : MvPolynomial.eval (x+e) A = 0) :
    Multiple B (fun t => pair L T (x+t • e) x * (1-t)^r -
      pair L T (x+t • e) (x+e) * (-t)^r) := by
  let E := fun i j (t : ℝ) => minor P Q i j (x+t • e) * ((-t)^i * (1-t)^j)
  have he : Multiple B (fun t => ∑ i∈range d, ∑ j∈range d, E i j t) := by
    refine Multiple.sum (F:=fun i t => ∑ j∈range d, E i j t) ?_
    intro i hi
    refine Multiple.sum (F:=E i) ?_
    intro j hj
    have hm := Multiple.of_line (F:=minor P Q i j) hb
      (h.minor_mod hd hu (mem_range.mp hi) (mem_range.mp hj))
    refine (hm.mul ((-X)^i * (1-X)^j)).congr ?_
    intro t
    simp [E]
  apply he.congr
  intro t
  have h₁ : x+t • e + (-t) • e = x := by simp
  have h₂ : x+t • e + (1-t) • e = x+e := by
    rw [add_assoc,← add_smul,add_sub_cancel,one_smul]
  obtain ⟨h₃,h₄⟩ := h.agree (x+t • e) (-t) (by rw [h₁,hx])
  obtain ⟨h₅,h₆⟩ := h.agree (x+t • e) (1-t) (by rw [h₂,hy])
  simp only [E]
  rw [← cross_expansion (h.degP _) (h.degQ _) (-t) (1-t),h₃,h₄,h₅,h₆,h₁,h₂]

end Plane
end Directions.Anti

