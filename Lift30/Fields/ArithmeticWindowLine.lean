/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWindowReal

/-!
# Lifting the packed image of a parabola to a short arithmetic progression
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


structure LineRun (P : Finset ℂ) (α δ : ℝ) (k : ℕ) : Prop where
  curve : ∀ x∈P, Par x
  step : δ≠0
  size : k+P.card≤(codes P).card+2
  mem : ∀ x∈P, ∃ i≤k, x.re=α+i*δ
  first : ∃ x∈P, x.re=α
  last : ∃ x∈P, x.re=α+k*δ

theorem add_bound (o : AddChar (params P∪(params P+params P)) f) :
    FibreBound (picture P f) 1 := by
  intro v
  apply card_le_one_iff.mpr
  intro a b ha hb
  obtain ⟨ha,h₁⟩ := mem_cell.mp ha
  obtain ⟨hb,h₂⟩ := mem_cell.mp hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact congrArg f (o.inject hx hy (h₁.trans h₂.symm))

theorem layer_phase (o : Packed P a w h k) (hz : z∈Directions.layer h (a*w^i)) :
    φ z=φ (a*w^i) := by
  rw [o.frame.coord_phase hz,phase_mul o.frame.anchor (by rw [norm_pow,o.frame.step,one_pow]),
    phase_pow o.frame.step]

theorem parabola (hp : ∀ x∈P,Par x) (hm : 2*(codes P).card+17≤5*P.card) :
    ∃ α δ k, LineRun P α δ k := by
  obtain ⟨f,hf⟩ := add_char (expanded P (sums P) (deltas P) (fun a d i => a+i*d))
  have o : AddChar (params P∪(params P+params P)) f := extend_add hf
  have hu := picture_unit P o.unit
  have hs := o.size hp
  have ht := o.count hp
  obtain ⟨a,w,h,k,H⟩ := (add_bound o).pack hu (by rw [←prod_card,ht,hs];exact hm)
  have hm' := H.size
  rw [hs,ht] at hm'
  have hl := (Nat.add_le_add_right (Nat.le_mul_of_pos_right k H.frame.pos) _).trans hm'
  obtain ⟨x,hx,h₀⟩ := mem_image.mp H.first
  change f x.re=a at h₀
  obtain ⟨δ,hδ,h₁⟩ := add_lift o H.stride
  have hn : δ≠0 := by
    intro e
    exact H.frame.infinite 1 one_pos (by rw [pow_one,←h₁,e,char_zero o])
  have he : ∀ y∈P, ∀ i≤k, f y.re∈Directions.layer h (a*w^i) → y.re=x.re+i*δ := by
    intro y hy i hi hh
    apply hf.sep _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hy)))
      _ (expanded_mem hx hδ (by omega : i≤(codes P).card+2))
    rw [add_step o,h₀,h₁]
    exact layer_phase H hh
  refine ⟨x.re,δ,k,hp,hn,hl,?_,⟨_,hx,rfl⟩,?_⟩
  · intro y hy
    obtain ⟨i,hi,hh⟩ := mem_stack.mp (H.sub (mem_image_of_mem _ hy))
    exact ⟨i,by omega,he y hy i (by omega) hh⟩
  obtain ⟨z,hz,hz'⟩ := H.last
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  exact ⟨_,hy,he _ hy k le_rfl hz'⟩

end Directions.BandGap.Lift.Drop.Gram.Window
