/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.GramGlobal
/-!
# Explicit step conditions and the rational minima at savings of four
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}


theorem compatible_two (hu : ‖g‖=1) (hg : Aperiodic g) : Compatible K 2 g ↔ g.re∈K := by
  constructor
  · rintro ⟨_,_,_,ha,_⟩
    exact ha.1
  intro h
  have hi := im_nonzero hu (fun he => hg 1 (by decide) (by simp [he]))
    (fun he => hg 2 (by decide) (by simp [he]))
  refine ⟨g.im,hi,im_square hu h,⟨h,1,K.one_mem,by simp⟩,?_⟩
  intro w hw
  have he : w^2=(1:ℂ)^2 := by rw [(mem_roots (by decide)).mp hw,one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with rfl|rfl <;>
    exact ⟨by simp,0,K.zero_mem,by simp⟩

theorem compatible_axis (ha : Admissible K h) (hw : IsPrimitiveRoot w h) :
    Compatible K h g ↔ Axes K w.im g := by
  have hh : 0<h := by have := ha.1;omega
  have hi := primitive_im (by have := ha.1;omega) hw
  constructor
  · rintro ⟨u,hu,_,⟨hr,b,hb,he⟩,hv⟩
    obtain ⟨_,c,hc,hf⟩ := hv w ((mem_roots hh).mpr hw.pow_eq_one)
    have hn : c≠0 := fun h => hi (by rw [hf,h,zero_mul])
    exact ⟨hr,b/c,K.div_mem hb hc,by rw [he,hf,←mul_assoc,div_mul_cancel₀ _ hn]⟩
  intro hg
  exact ⟨_,hi,(axes_primitive ha hw).2.1,hg,fun _ hx => roots_axes ha hw hx⟩

theorem compatible_four : Compatible K 4 g ↔ g.re∈K ∧ g.im∈K := by
  rw [compatible_axis (four_admissible K) Complex.isPrimitiveRoot_I,Complex.I_im]
  simp [Axes]

theorem compatible_six : Compatible K 6 g ↔ g.re∈K ∧ ∃ b∈K, g.im=b*Real.sqrt 3 := by
  have hw := Complex.isPrimitiveRoot_exp 6 (by decide)
  have hi : (Complex.exp (2 * ↑Real.pi * Complex.I / (6:ℂ))).im=Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi:ℂ) * Complex.I / 6 = ((Real.pi/3:ℝ):ℂ)*Complex.I by push_cast;ring]
    simp [Complex.exp_im,Real.sin_pi_div_three]
  rw [compatible_axis (six_admissible K) hw]
  norm_num only [Nat.cast_ofNat] at *
  rw [hi]
  have h₂ : (2:ℝ)∈K := by norm_num
  constructor
  · rintro ⟨hr,b,hb,he⟩
    exact ⟨hr,b/2,K.div_mem hb h₂,by rw [he];ring⟩
  rintro ⟨hr,b,hb,he⟩
  exact ⟨hr,b*2,K.mul_mem hb h₂,by rw [he];ring⟩

def FourResidue (n : ℕ) : Prop := n%6=2 ∨ n%6=4 ∨ n%6=5

theorem four_minima (h : Five) :
    ∃ N, ∀ P : Finset ℂ, N≤P.card → FourResidue P.card →
      IsLeast {m | FrameCount ⊥ P.card m} (2*P.card-4) ∧
      IsLeast {m | LatticeCount P.card m} (2*P.card-4) ∧
      (General P ∧ Over ⊥ P ∧ (lines P).card=2*P.card-4 ↔ Four P ⊥) := by
  obtain ⟨N,hN⟩ := rational h
  obtain ⟨M,hM⟩ := h.rational_minimum
  refine ⟨max (max N M) 7,?_⟩
  intro P hn hr
  unfold FourResidue at hr
  have he : Arithmetic.minimum P.card=2*P.card-4 := by
    unfold Arithmetic.minimum Arithmetic.saving
    split_ifs <;> omega
  have hm := hM P.card (by omega)
  rw [he] at hm
  refine ⟨hm.1,hm.2.2,?_⟩
  rw [←hN P (by omega)]
  have h₁ : (lines P).card=2*P.card-4 ↔ (lines P).card+4=2*P.card := by omega
  rw [h₁]

end Directions.BandGap.Lift.Drop.Gram
