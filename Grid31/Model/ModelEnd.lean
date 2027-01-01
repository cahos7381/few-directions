/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Model.ModelPrimitive

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

namespace Model

def coeVec (v : Vec ℤ) : Vec ℝ := fun j => (v j:ℝ)

theorem cast_val (G : Form ℤ) (x y : ℤ) :
    G.real.val x y = (G.val x y:ℝ) := by
  simp [Form.real,Form.val]

theorem cast_disc (G : Form ℤ) : G.real.disc = (G.disc:ℝ) := by
  simp [Form.real,Form.disc]

theorem smul_val (q : Vec ℝ) (c x y : ℝ) :
    (form (c • q)).val x y = c * (form q).val x y := by
  simp only [form,Form.val,Pi.smul_apply,smul_eq_mul]
  ring

theorem smul_disc (q : Vec ℝ) (c : ℝ) :
    (form (c • q)).disc = c^3 * (form q).disc := by
  simp only [form,Form.disc,Pi.smul_apply,smul_eq_mul]
  ring

theorem real_model {N : ℕ} (hn : 7 ≤ N) (F : Form ℝ) (hd : F.disc ≠ 0)
    (S : Points) (hb : Inside N S) (hc : OnReal F S) (hs : 5 ≤ S.card) :
    ∃ G : Form ℤ, G.bounded (N^16) ∧ G.primitive ∧ G.disc ≠ 0 ∧ Lies G S ∧
      ∃ c : ℝ, c ≠ 0 ∧ ∀ x y : ℝ, F.val x y = c * G.real.val x y := by
  obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq hs
  obtain ⟨v,hv,hb',hc'⟩ := small_kernel hn (T:=T) (fun z hz => hb z (hT hz)) hcard
  obtain ⟨u,hu,hb'',hpr,hc''⟩ := prim _ v hv hb' hc'
  have hT' : OnReal F T := fun z hz => hc z (hT hz)
  have hzero (z : Pt) (hz : z ∈ T) : eval z (coeVec u) = 0 := by
    change (form u).real.val z.1 z.2 = 0
    rw [cast_val,hc'' z hz,Int.cast_zero]
  have hne : coeVec u ≠ 0 := by
    intro e
    apply hu
    funext j
    have h : (u j:ℝ) = 0 := congrFun e j
    exact_mod_cast h
  obtain ⟨c,hcst⟩ := unique (general hd hT') hcard (q:=vec F) hT' hzero hne
  have he : F = form (c • coeVec u) := congrArg form hcst
  have hd' : F.disc = c^3 * ((form u).disc:ℝ) := by
    rw [he,smul_disc,← cast_disc]
    rfl
  have hcn : c ≠ 0 := by
    intro e
    exact hd (by rw [hd',e]; simp)
  have hv' (x y : ℝ) : F.val x y = c * (form u).real.val x y := by
    rw [he,smul_val]
    rfl
  refine ⟨form u,hb'',hpr,?_,?_,c,hcn,hv'⟩
  · intro e
    exact hd (by rw [hd',e]; simp)
  intro z hz
  have h := hc z hz
  rw [hv',cast_val] at h
  exact_mod_cast (mul_eq_zero.mp h).resolve_left hcn

end Model

/-- Five grid points on a nonsingular real conic give a primitive integral model
of height at most N^16. No integrality of the input coefficients is required. -/
theorem integralModel : IntegralModel := by
  filter_upwards [eventually_ge_atTop 7] with N hn
  exact Model.real_model hn

end Directions.Grid
