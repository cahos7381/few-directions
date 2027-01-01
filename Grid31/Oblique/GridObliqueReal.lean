/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Oblique.GridObliqueTrace
public import Grid31.Grid.GridResult
public import Grid31.Model.ModelEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! Determine the entire real equation of every oblique extremizer. -/

theorem Form.mixed_scale {F G : Form ℝ} {c : ℝ}
    (he : ∀ x y : ℝ, F.val x y = c*G.val x y) : F.b = c*G.b := by
  have h₀ := he 0 0
  have h₁ := he 1 0
  have h₂ := he 0 1
  have h₃ := he 1 1
  unfold Form.val at h₀ h₁ h₂ h₃
  linarith only [h₀,h₁,h₂,h₃]

namespace Oblique.Copy

variable {N : ℕ} {F : Form ℝ} {S : Points}
variable (p : Copy N)

def X (x : ℝ) := reflection N p.rx x-p.x0
def Y (y : ℝ) := reflection N p.ry y-p.y0

def eqn (x y : ℝ) := (p.X x-p.Y y)^2 - 3*(p.X x+p.Y y) + 2

def Matches (G : Form ℝ) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ ∀ x y : ℝ, G.val x y = c*p.eqn x y

def model : Form ℝ :=
  let u := p.X 0
  let v := p.Y 0
  ⟨1,-2*direction p.rx*direction p.ry,1,direction p.rx*(2*(u-v)-3),
    direction p.ry*(2*(v-u)-3),(u-v)^2-3*(u+v)+2⟩

theorem model_val (x y : ℝ) : p.model.val x y = p.eqn x y := by
  unfold model Form.val eqn X Y
  cases p.rx <;> cases p.ry <;> simp [direction,reflection] <;> ring

theorem model_matches : p.Matches p.model :=
  ⟨1,one_ne_zero,fun x y => by rw [p.model_val,one_mul]⟩

theorem model_mixed : p.model.b ≠ 0 := by
  dsimp only [model]
  cases p.rx <;> cases p.ry <;> norm_num [direction]

theorem model_disc : p.model.disc = -36 := by
  dsimp only [model,Form.disc]
  cases p.rx <;> cases p.ry <;> simp only [direction,ite_true,ite_false,Bool.false_eq_true] <;> ring

theorem eqn_cast (i : ℤ × ℤ) :
    p.eqn i.1 i.2 = (((p.x i-p.y i)^2-3*(p.x i+p.y i)+2:ℤ):ℝ) := by
  simp [eqn,X,Y,Copy.x,Copy.y,reflection_cast]

variable {p}

theorem Matches.valid (h : p.Matches F) : F.disc ≠ 0 ∧ F.b ≠ 0 := by
  obtain ⟨c,hc,he⟩ := h
  have hv : ∀ x y : ℝ, F.val x y = c*p.model.val x y := by
    intro x y
    rw [p.model_val,he]
  rw [Form.disc_scale hv,p.model_disc,Form.mixed_scale hv]
  exact ⟨mul_ne_zero (pow_ne_zero _ hc) (by norm_num),mul_ne_zero hc p.model_mixed⟩

theorem Matches.on_trace (h : p.Matches F) (hn : 10000 ≤ N) : p.trace ⊆ locus N F := by
  obtain ⟨_,_,he⟩ := h
  apply locus_contains (p.trace_inside hn)
  intro i hi
  have hv := p.trace_fits hn i hi
  unfold Fits at hv
  rw [he,p.eqn_cast,hv,Int.cast_zero,mul_zero]

theorem identify (hf : F.disc ≠ 0) (ho : OnReal F S)
    (hs : 5 ≤ S.card) (hp : ∀ i ∈ S, p.Fits i) : p.Matches F := by
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq hs
  have ht : OnReal F T := fun i hi => ho i (hT hi)
  have hu : OnReal p.model T := by
    intro i hi
    have hv := hp i (hT hi)
    unfold Fits at hv
    rw [p.model_val,p.eqn_cast,hv,Int.cast_zero]
  have hv : Model.vec p.model ≠ 0 := by
    intro he
    exact p.model_mixed (show p.model.b = 0 from congrFun he 1)
  obtain ⟨c,he⟩ := Model.unique (Model.general hf ht) hc
    (q:=Model.vec F) (v:=Model.vec p.model) ht hu hv
  have hF : F = Model.form (c • Model.vec p.model) := congrArg Model.form he
  have hval (x y : ℝ) : F.val x y = c*p.model.val x y := by
    rw [hF,Model.smul_val,Model.form_vec]
  have hne : c ≠ 0 := fun h => hf (by rw [Form.disc_scale hval,h];simp)
  exact ⟨c,hne,fun x y => by rw [hval,p.model_val]⟩

end Oblique.Copy

end Directions.Grid
