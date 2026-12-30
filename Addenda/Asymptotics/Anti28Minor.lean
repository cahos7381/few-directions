module

public import Addenda.Asymptotics.Anti28Remainder

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


namespace Plane
open Polynomial

variable {ι : Type*} [Fintype ι] {p : ι → V} {S : Finset ι} {T L : ι → V → ℝ}
variable {r d : ℕ} {A : Ring3} {P Q : V → Polynomial ℝ} {e : V}

theorem univariate (D : Ring3) (x e : V) :
    ∃ R : Polynomial ℝ, ∀ t : ℝ, R.eval t = MvPolynomial.eval (x+t • e) D := by
  induction D using MvPolynomial.induction_on with
  | C a => exact ⟨C a,by simp⟩
  | add a b ha hb =>
    obtain ⟨R,hR⟩ := ha
    obtain ⟨U,hU⟩ := hb
    exact ⟨R+U,by simp [hR,hU]⟩
  | mul_X a i ha =>
    obtain ⟨R,hR⟩ := ha
    exact ⟨R*(C (x i)+X*C (e i)),by simp [hR]; exact fun t => Or.inl (mul_comm _ _)⟩

structure Reduced (p : ι → V) (T L : ι → V → ℝ) (A : Ring3) (e : V) (r d : ℕ)
    (P Q : V → Polynomial ℝ) : Prop where
  first : Fiber (r+r) P
  second : Fiber r Q
  degP : ∀ x, (P x).natDegree < d
  degQ : ∀ x, (Q x).natDegree < d
  agree : ∀ x t, MvPolynomial.eval (x+t • e) A=0 →
    (P x).eval t = pair L T x (x+t • e) ∧ (Q x).eval t = t^r
  row : ∀ i, P (p i) = C (T i e) * Q (p i)

theorem reduce_table (h : Table p r T L) (hd : Dense p S A d (3*r-1))
    (hr : 1≤r) (he : MvPolynomial.eval e A ≠ 0) :
    ∃ P Q, Reduced p T L A e r d P Q := by
  obtain ⟨B,hB,hv,hc⟩ := Fiber.line (Form.of_rep hd.form) e
  have hb : Fiber.Divisor B d (MvPolynomial.eval e A) :=
    ⟨hB,hc,lt_of_lt_of_le (by decide : 0 < 2) hd.deg,he⟩
  obtain ⟨R,hR,hF⟩ := Fiber.table h.forms h.rows.form e
  obtain ⟨P,hP,hD,h₁⟩ := hb.reduce hR
  obtain ⟨Q,hQ,hE,h₂⟩ := hb.reduce (Fiber.pow r)
  refine ⟨P,Q,hP,hQ,hD,hE,?_,?_⟩
  · intro x t hz
    obtain ⟨U,hU⟩ := h₁ x
    obtain ⟨W,hW⟩ := h₂ x
    have hp := congrArg (eval t) hU
    have hq := congrArg (eval t) hW
    simp only [eval_sub,eval_mul,hF,hv,hz,zero_mul] at hp
    simp only [eval_sub,eval_mul,eval_X_pow,hv,hz,zero_mul] at hq
    exact ⟨(sub_eq_zero.mp hp).symm,(sub_eq_zero.mp hq).symm⟩
  intro i
  apply hb.unique (p i) (hD _)
  · exact (natDegree_mul_le.trans_lt (by rw [natDegree_C,zero_add]; exact hE _))
  obtain ⟨D,hmod⟩ := h.row_mod hd (by omega) i
  obtain ⟨U,hU⟩ := univariate D (p i) e
  have hw : B (p i) ∣ R (p i) - C (T i e) * X^r := by
    refine ⟨U,?_⟩
    apply Polynomial.funext
    intro t
    rw [eval_sub,eval_mul,eval_mul,eval_C,eval_X_pow,hF,hv,hU,← hmod]
    rw [show p i + t • e = t • e + (1:ℝ) • p i by rw [one_smul,add_comm]]
    rw [h.rows.shift,h.rows.form i |>.homogeneous,mul_comm (T i e)]
  have hk := dvd_add (dvd_sub hw (h₁ (p i))) (dvd_mul_of_dvd_right (h₂ (p i)) (C (T i e)))
  convert hk using 1
  ring

def minor (P Q : V → Polynomial ℝ) (i j : ℕ) (x : V) : ℝ :=
  (P x).coeff i * (Q x).coeff j - (P x).coeff j * (Q x).coeff i

theorem Reduced.minor_mod (h : Reduced p T L A e r d P Q)
    (hd : Dense p S A d (3*r-1)) (hu : d≤r+1)
    {i j : ℕ} (hi : i<d) (hj : j<d) :
    ∃ D : Ring3, ∀ x, minor P Q i j x =
      MvPolynomial.eval x A * MvPolynomial.eval x D := by
  by_cases hne : i=j
  · subst j
    exact ⟨0,by simp [minor]⟩
  have ha := (h.first.coeff i).mul (h.second.coeff j)
  have hb := (h.first.coeff j).mul (h.second.coeff i)
  rw [show r+r-j+(r-i)=r+r-i+(r-j) by omega] at hb
  apply hd.divide (ha.sub hb) (by omega)
  intro k _
  simp only [h.row,coeff_C_mul]
  ring

end Plane
end Directions.Anti

