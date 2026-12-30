/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWindowOpen

/-!
# Exact geometric realizations of the finite patterns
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

def Geometry (K : IntermediateField ℚ ℝ) (P : Finset ℂ) (M₀ : Mask) (h k : ℕ) : Prop :=
  (∃ a w, Corona.Frame a w h (k+1) ∧ Compatible K h w ∧ P=M₀.image (ellipsePt a w)) ∨
  (h=1 ∧ ∃ α δ, δ≠0 ∧ P=M₀.image (linePt α δ)) ∨
  ((h=1 ∨ h=2) ∧ ∃ α β, α≠0 ∧ β≠0 ∧ β^2≠1 ∧ β+β⁻¹∈K ∧ P=M₀.image (pairPt α β))

theorem PairRun.subset (o : PairRun P α β h k) : P⊆(board h k).image (pairPt α β) := by
  intro x hx
  have hh : 0<h := by have := o.signs;omega
  obtain ⟨i,hi,he|⟨h',he⟩⟩ := o.mem _ hx
  · exact mem_image.mpr ⟨(i,1),board_mem.mpr ⟨hi,(mem_roots hh).mpr (one_pow h)⟩,
      by rw [he];apply Complex.ext <;> simp [pairPt,signed,point]⟩
  exact mem_image.mpr ⟨(i,-1),board_mem.mpr ⟨hi,(mem_roots hh).mpr (by rw [h'];norm_num)⟩,
    by rw [he];apply Complex.ext <;> simp [pairPt,signed,point]⟩

theorem LineRun.subset (o : LineRun P α δ k) : P⊆(board 1 k).image (linePt α δ) := by
  intro x hx
  obtain ⟨i,hi,he⟩ := o.mem _ hx
  exact mem_image.mpr ⟨(i,1),board_mem.mpr ⟨hi,(mem_roots one_pos).mpr (one_pow _)⟩,
    (line_par _ _ _).eq (o.curve _ hx) he.symm⟩

theorem Model.geometry (o : Model K P) :
    ∃ h k M₀, M₀⊆board h k ∧ Geometry K P M₀ h k ∧ k*h+P.card≤(codes P).card+2 := by
  rcases o with ⟨a,w,h,k,H,hc⟩|⟨α,δ,k,H⟩|⟨α,β,h,k,H,ht⟩
  · have hl := H.size
    rw [prod_card] at hl
    exact ⟨h,k,pullback P h k (ellipsePt a w),pullback_sub,.inl ⟨a,w,H.frame,hc,
      (pullback_image (by rw [ellipse_image];exact H.sub)).symm⟩,hl⟩
  · exact ⟨1,k,pullback P 1 k (linePt α δ),pullback_sub,.inr (.inl ⟨rfl,α,δ,H.step,
      (pullback_image H.subset).symm⟩),by rw [mul_one];exact H.size⟩
  exact ⟨h,k,pullback P h k (pairPt α β),pullback_sub,.inr (.inr ⟨H.signs,α,β,H.scale,
    H.step,H.free,ht,(pullback_image H.subset).symm⟩),H.size⟩

namespace Geometry
variable (o : Geometry K P M₀ h k)
include o

theorem data : ∃ pt lab, Chart h k pt lab ∧ P=M₀.image pt := by
  rcases o with ⟨a,w,hf,_,he⟩|⟨rfl,α,δ,hd,he⟩|⟨hh,α,β,ha,hb,hf,_,he⟩
  · exact ⟨_,_,ellipse_chart hf,he⟩
  · exact ⟨_,_,line_chart hd,he⟩
  exact ⟨_,_,pair_chart ha hb hf hh,he⟩

theorem pos : 0<h := by
  obtain ⟨_,_,o,_⟩ := o.data
  exact o.pos

theorem bound (hb : OrderBound K t) : h≤t := by
  have := hb.six
  rcases o with ⟨_,_,_,hc,_⟩|⟨rfl,_⟩|⟨hh,_⟩
  · exact hc.bound hb
  · omega
  omega

theorem size (hs : M₀⊆board h k) : P.card=M₀.card := by
  obtain ⟨_,_,H,rfl⟩ := o.data
  exact H.card hs

theorem count (hs : M₀⊆board h k) : (codes P).card=(labelsOf M₀).card := by
  obtain ⟨_,_,H,rfl⟩ := o.data
  exact H.count hs

end Geometry

end Directions.BandGap.Lift.Drop.Gram.Window
