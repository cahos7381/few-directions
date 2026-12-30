/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdCentre
public import Mathlib.Analysis.Real.Cardinality

/-!
# Generic angular parameters for finite real sums and products
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ}
local notation "φ" => Corona.phase


structure AddChar (S : Finset ℝ) (f : ℝ → ℂ) : Prop where
  unit : ∀ x, ‖f x‖=1
  add : ∀ x y, f (x+y)=f x*f y
  sep : ∀ x∈S, ∀ y∈S, φ (f x)=φ (f y) → x=y

theorem add_char (S : Finset ℝ) : ∃ f, AddChar S f := by
  let b : ℚ × ↥S × ↥S → ℝ := fun (q,x,y) => q/((x:ℝ)-y)
  have ht : Set.range b ≠ Set.univ := fun he =>
    Set.not_countable_univ (α:=ℝ) (he ▸ Set.countable_range b)
  obtain ⟨t,ht⟩ := (Set.ne_univ_iff_exists_notMem _).mp ht
  let f : ℝ → ℂ := fun x => Free.orbit (t*x)
  have hu : ∀ x, ‖f x‖=1 := by
    intro x
    unfold f Free.orbit
    rw [Complex.norm_exp]
    simp
  refine ⟨f,hu,fun x y => by unfold f;rw [mul_add,Free.orbit_add],?_⟩
  intro x hx y hy he
  have hh := (phase_eq (hu _) (hu _)).mp he
  obtain ⟨q,hq⟩ := Free.free_eq.mp (Free.orbit_eq.mpr hh)
  by_contra hn
  exact ht ⟨(q,⟨x,hx⟩,⟨y,hy⟩),(div_eq_iff (sub_ne_zero.mpr hn)).mpr (by
    rw [mul_sub];exact hq.symm)⟩

/-- A multiplicative character separating absolute values up to torsion. -/
structure MulChar (S : Finset ℝ) (f : ℝ → ℂ) : Prop where
  unit : ∀ x, ‖f x‖=1
  mul : ∀ x y, x≠0 → y≠0 → f (x*y)=f x*f y
  neg : ∀ x, x≠0 → f (-x)= -(f x)
  sep : ∀ x∈S, ∀ y∈S, x≠0 → y≠0 → φ (f x)=φ (f y) → x=y ∨ x= -y

theorem mul_char (S : Finset ℝ) : ∃ f, MulChar S f := by
  obtain ⟨g,hg⟩ := add_char (S.image Real.log)
  let f : ℝ → ℂ := fun t => if 0<t then g (Real.log t) else -g (Real.log t)
  have hp : ∀ t, φ (f t)=φ (g (Real.log t)) := by
    intro t
    unfold f
    split
    · rfl
    exact phase_neg (hg.unit _)
  refine ⟨f,?_,?_,?_,?_⟩
  · intro t
    unfold f
    split <;> simp [hg.unit]
  · intro x y hx hy
    unfold f
    rw [Real.log_mul hx hy,hg.add]
    rcases lt_or_gt_of_ne hx with h|h <;> rcases lt_or_gt_of_ne hy with e|e
    · simp [h.not_gt,e.not_gt,mul_pos_of_neg_of_neg h e]
    · simp [h.not_gt,e,(mul_neg_of_neg_of_pos h e).not_gt]
    · simp [h,e.not_gt,(mul_neg_of_pos_of_neg h e).not_gt]
    simp [h,e,mul_pos h e]
  · intro x hx
    unfold f
    rcases lt_or_gt_of_ne hx with h|h
    · simp [h,h.not_gt]
    simp [h,h.not_gt]
  intro x hx y hy hx' hy' he
  rw [hp,hp] at he
  have hi := hg.sep _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) he
  have hl : |x|=|y| := Real.log_injOn_pos (abs_pos.mpr hx') (abs_pos.mpr hy')
    (by rw [Real.log_abs,Real.log_abs];exact hi)
  exact abs_eq_abs.mp hl

theorem MulChar.eq (o : MulChar S f) (hx : α∈S) (hy : β∈S)
    (hx' : α≠0) (hy' : β≠0) (he : f α=f β) : α=β := by
  refine (o.sep _ hx _ hy hx' hy' (congrArg φ he)).resolve_right ?_
  intro h
  rw [h,o.neg _ hy'] at he
  exact unit_ne (o.unit _) (neg_eq_self.mp he)

theorem MulChar.opp (o : MulChar S f) (hx : α∈S) (hy : β∈S)
    (hx' : α≠0) (hy' : β≠0) (he : f α= -f β) : α= -β := by
  have hp := congrArg φ he
  rw [phase_neg (o.unit _)] at hp
  refine (o.sep _ hx _ hy hx' hy' hp).resolve_left ?_
  rintro rfl
  exact unit_ne (o.unit _) (neg_eq_self.mp he.symm)

end Directions.BandGap.Lift.Drop.Gram.Three
