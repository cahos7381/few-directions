module

public import Directions.NearMinimum.SpreadCapture
public import Directions.Occupancy.ThirdCross

/-!
# Coordinate-free input data for the observation problem
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}
    {d₁ : ℕ → Tri} {h : ℕ} {f : Form} {wgt : ℂ → ℕ}
    {g : ℕ}

namespace Tri

/-- Negative ratios are allowed, including the half-turn. -/
def Homothetic (d e : Tri) : Prop := ∃ t : ℝ, t ≠ 0 ∧
    t • (d.b-d.a) = e.b-e.a ∧ t • (d.c-d.a) = e.c-e.a

def move (F : PlaneMap) (d : Tri) : Tri := ⟨F d.a,F d.b,F d.c⟩

theorem move_pts (F : PlaneMap) (d : Tri) : (d.move F).pts = d.pts.image F := by
  simp [pts,move]

theorem move_proper (F : PlaneMap) (hd : d.Proper P) : (d.move F).Proper (P.image F) := by
  obtain ⟨ha,hb,hc,h₁,h₂,h₃⟩ := hd
  exact ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb,mem_image_of_mem _ hc,
    F.injective.ne h₁,F.injective.ne h₂,F.injective.ne h₃⟩

theorem hom_iff {e : Tri} (F : PlaneMap) :
    (d.move F).Homothetic (e.move F) ↔ d.Homothetic e := by
  simp only [Homothetic,move,affine_sub,← map_smul,F.linear.injective.eq_iff]

theorem of_shape {e : Tri} (hd : d.a.re ≠ d.b.re) (he : e.a.re ≠ e.b.re)
    (hh : d.shape = e.shape) : d.Homothetic e := by
  have ht := congrArg Shape.t hh
  have hu := congrArg Shape.u hh
  have hv := congrArg Shape.v hh
  have h₁ := sub_ne_zero.mpr hd.symm
  have h₂ := sub_ne_zero.mpr he.symm
  simp only [shape,triangle,ratio hd,ratio he,div_eq_div_iff h₁ h₂] at ht hu hv
  refine ⟨(e.b.re-e.a.re)/(d.b.re-d.a.re),div_ne_zero h₂ h₁,?_,?_⟩
  all_goals
    apply Complex.ext <;> simp only [smul_re,smul_im,sub_re,sub_im,smul_eq_mul] <;>
      field_simp <;> linarith

end Tri

structure Family (P : Finset ℂ) (I : Finset ℕ) (d : ℕ → Tri) : Prop where
  valid : ∀ i ∈ I, (d i).Proper P
  overlap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 5 ≤ ((d i).pts ∪ (d j).pts).card
  distinct : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬(d i).Homothetic (d j)

theorem Family.diagram (a : Family P I d₁) (hp : General P) (F : PlaneMap)
    (hf : Set.InjOn re ↑(P.image F)) :
    ∃ b : Diagram (P.image F) I, b.d = fun i => (d₁ i).move F := by
  have hv (i) (hi : i ∈ I) := Tri.move_proper F (a.valid i hi)
  refine ⟨⟨hp.image_affine F,hf,_,hv,?_,?_⟩,rfl⟩
  · intro i hi j hj h
    rw [Tri.move_pts,Tri.move_pts,←image_union,card_image_of_injective _ F.injective]
    exact a.overlap _ hi _ hj h
  have hs (i) (hi : i ∈ I) : ((d₁ i).move F).a.re ≠ ((d₁ i).move F).b.re := by
    obtain ⟨ha,hb,_,hab,_⟩ := hv i hi
    exact fun he => hab (hf ha hb he)
  intro i hi j hj he
  by_contra h
  exact a.distinct i hi j hj h ((Tri.hom_iff F).mp (Tri.of_shape (hs i hi) (hs j hj) he))

end Spread

end Views

end Directions
