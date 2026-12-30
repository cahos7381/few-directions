/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWindowChart

/-!
# Arithmetic and signed geometric charts on open conics
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


variable {M₀ M₁ : Mask} {p v b₀ : Address} {e L₀ : ℕ}

open Hyper

def linePt (α δ : ℝ) (p : Address) : ℂ :=
  ⟨α+p.1*δ,(α+p.1*δ)^2⟩

def lineLab (α δ : ℝ) (p : Address) := wrap (2*α+p.1*δ)

theorem line_par (α δ : ℝ) (p : Address) : Par (linePt α δ p) := rfl

theorem board_one (hp : p∈board 1 k) : p.2=1 := by
  simpa using (mem_roots one_pos).mp (board_mem.mp hp).2

theorem line_inj (hd : δ≠0) : Set.InjOn (linePt α δ) (board 1 k) := by
  intro p hp v hv he
  have h := congrArg Complex.re he
  change α+p.1*δ=α+v.1*δ at h
  exact Prod.ext (Nat.cast_injective (mul_right_cancel₀ hd (add_left_cancel h)))
    ((board_one hp).trans (board_one hv).symm)

theorem line_chart (hd : δ≠0) : Chart 1 k (linePt α δ) (lineLab α δ) := by
  refine ⟨one_pos,line_inj hd,?_,?_⟩
  · intro p hp v hv he
    have h := wrap_injective he
    exact Prod.ext (Nat.cast_injective (mul_right_cancel₀ hd (add_left_cancel h)))
      ((board_one hp).trans (board_one hv).symm)
  intro p hp v hv hn
  have he : linePt α δ p≠linePt α δ v := fun h => hn (line_inj hd hp hv h)
  have ht := line_par α δ p
  have hu := line_par α δ v
  rw [←wrap_chart (code_norm (sub_ne_zero.mpr he)) (mt
    (code_eq_neg_one_iff (sub_ne_zero.mpr he)).mp (sub_ne_zero.mpr (ht.re_ne hu he))),ht.slope hu he]
  simp only [linePt,lineLab,combine,Nat.cast_add]
  congr 1
  ring

def signed (α β : ℝ) (p : Address) : ℝ := α*β^p.1*p.2.re
def pairPt (α β : ℝ) (p : Address) : ℂ := ⟨signed α β p,(signed α β p)⁻¹⟩
def pairLab (α β : ℝ) (p : Address) := -wrap (signed (α^2) β p)

theorem board_two (hh : h=1 ∨ h=2) (hp : p∈board h k) :
    p.2=1 ∨ (h=2 ∧ p.2= -1) := by
  rcases hh with rfl|rfl
  · exact .inl (board_one hp)
  have he := (mem_roots (show 0<2 by decide)).mp (board_mem.mp hp).2
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans (one_pow 2).symm)).imp_right (fun h => ⟨rfl,h⟩)

theorem board_sign (hh : h=1 ∨ h=2) (hp : p∈board h k) :
    p.2.re^2=1 ∧ p.2.im=0 := by
  rcases board_two hh hp with h'|⟨_,h'⟩ <;> simp [h']

theorem signed_inj (ha : α≠0) (hb : β≠0) (hf : β^2≠1) (hh : h=1 ∨ h=2) :
    Set.InjOn (signed α β) (board h k) := by
  intro p hp v hv he
  obtain ⟨h₁,h₂⟩ := board_sign hh hp
  obtain ⟨h₃,h₄⟩ := board_sign hh hv
  unfold signed at he
  have he' := congrArg (·^2) he
  simp only [mul_pow,h₁,h₃,mul_one,←pow_mul] at he'
  rw [mul_comm p.1,mul_comm v.1,pow_mul,pow_mul] at he'
  have h' := pow_right_injective₀ (sq_pos_of_ne_zero hb) hf
    (mul_left_cancel₀ (pow_ne_zero 2 ha) he')
  exact Prod.ext h' (Complex.ext (mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero _ hb))
    (by rw [h'] at he;exact he)) (h₂.trans h₄.symm))

theorem pair_hyp (ha : α≠0) (hb : β≠0) (hh : h=1 ∨ h=2) (hp : p∈board h k) :
    Hyp (pairPt α β p) := by
  have hn : p.2.re≠0 := by
    intro he
    have := (board_sign hh hp).1
    simp [he] at this
  exact mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hb)) hn)

theorem pair_chart (ha : α≠0) (hb : β≠0) (hf : β^2≠1) (hh : h=1 ∨ h=2) :
    Chart h k (pairPt α β) (pairLab α β) := by
  have hi : Set.InjOn (pairPt α β) (board h k) :=
    fun _ hp _ hv he => signed_inj ha hb hf hh hp hv (congrArg Complex.re he)
  refine ⟨by omega,hi,fun _ hp _ hv he =>
    signed_inj (pow_ne_zero 2 ha) hb hf hh hp hv (wrap_injective (neg_injective he)),?_⟩
  intro p hp v hv hn
  rw [chord_code (pair_hyp ha hb hh hp) (pair_hyp ha hb hh hv)
    (fun h => hn (hi hp hv h))]
  simp only [pairLab,pairPt,signed,combine,pow_add,Complex.mul_re,(board_sign hh hp).2]
  congr 2
  ring

end Directions.BandGap.Lift.Drop.Gram.Window
