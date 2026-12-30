/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWindowTrace

/-!
# A uniform inverse theorem through twice the cardinality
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


namespace LineRun
variable (o : LineRun P α δ k)
include o

omit o in
theorem general_of (hp : ∀ x∈P, Par x) : General P := by
  intro x hx y hy z hz hxy hxz hyz hc
  have ht := congrArg chart ((collinear_iff_code hxy hxz).mp hc)
  rw [(hp _ hy).slope (hp _ hx) hxy.symm,
    (hp _ hz).slope (hp _ hx) hxz.symm] at ht
  exact hyz ((hp _ hy).eq (hp _ hz) (add_right_cancel ht))

omit o in
theorem over_of (hδ : δ≠0) (hp : ∀ x∈P, Par x)
    (hs : ∀ x∈P, ∃ i : ℕ, x.re=α+i*δ) (K : IntermediateField ℚ ℝ) : Over K P := by
  let F := changeAxes (1/δ) 0 (-(2*α)/δ^2) (1/δ^2) (-α/δ) (α^2/δ^2)
    (by simp [hδ])
  have he : ∀ z∈P.image F, PointOver K z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi⟩ := hs _ hx
    have hr : (F x).re=i := by
      simp only [F,changeAxes_re,hi]
      field_simp
      ring
    have hm : (F x).im=(i:ℝ)^2 := by
      simp only [F,changeAxes_im,(show x.im=x.re^2 from hp _ hx),hi]
      field_simp
      ring
    exact ⟨by rw [hr];simp,by rw [hm,pow_two];exact K.mul_mem (K.natCast_mem i) (K.natCast_mem i)⟩
  have h := over_image (of_coordinates he) F.symm
  rwa [image_affine_symm] at h

theorem general : General P := general_of o.curve

theorem over (K : IntermediateField ℚ ℝ) : Over K P := by
  refine over_of (α:=α) o.step o.curve ?_ K
  intro x hx
  obtain ⟨i,_,hi⟩ := o.mem _ hx
  exact ⟨i,hi⟩

end LineRun

/-- A single cyclic layer step, an additive step, or a signed multiplicative step.
In all three cases the actual direction count bounds the capacity of the containing
progression. -/
def Model (K : IntermediateField ℚ ℝ) (P : Finset ℂ) : Prop :=
  (∃ a w h k, Packed P a w h k ∧ Compatible K h w) ∨
  (∃ α δ k, LineRun P α δ k) ∨
  (∃ α β h k, PairRun P α β h k ∧ β+β⁻¹∈K)

theorem Model.valid (o : Model K P) : General P ∧ Over K P := by
  rcases o with ⟨_,_,_,_,H,hc⟩|⟨_,_,_,H⟩|⟨_,_,_,_,H,ht⟩
  · exact ⟨H.unit.general,hc.over (unit_ne H.frame.anchor) H.sub⟩
  · exact ⟨H.general,H.over K⟩
  exact ⟨Hyper.general H.curve,H.over ht⟩

theorem global (hg : General P) (hp : Over K P) (hb : OrderBound K t)
    (hn : 3*t+19≤P.card) (hm : (lines P).card≤2*P.card)
    (ha : ∃ F : PlaneMap, Alternatives (P.image F)) :
    ∃ F : PlaneMap, Model K (P.image F) := by
  obtain ⟨F,hF⟩ := ha
  refine ⟨F,?_⟩
  have hv := hg.image_affine F
  have hk := over_image hp F
  have hc := card_image_of_injective P F.injective
  have hl := card_codes_affine F P
  have ht := hb.six
  rw [card_lines] at hm
  rcases hF with hd|hr|hh|⟨p,r,hout⟩
  · have hu : UnitSet (P.image F) := by
      by_cases hz : 0∈P.image F
      · have hw : UnitSet ((P.image F).erase 0) := fun _ hx =>
          (hd _ (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
        have hv' : General (insert 0 ((P.image F).erase 0)) := by rwa [insert_erase hz]
        have := card_erase_of_mem hz
        have hq := centred hw (hk.mono (erase_subset ..)) hb (hv'.antipodeFree hw)
        rw [insert_erase hz] at hq
        omega
      exact fun _ hx => (hd _ hx).resolve_left (fun h => hz (h ▸ hx))
    obtain ⟨a,w,h,k,o,hc',_⟩ := elliptic hu hk hb (by omega)
    exact .inl ⟨_,_,_,_,o,hc'⟩
  · exact .inr (.inl (parabola hr (by omega)))
  · have hu : ∀ x∈P.image F,Hyp x := by
      by_cases hz : 0∈P.image F
      · have hw : ∀ x∈(P.image F).erase 0,Hyp x := fun _ hx =>
          (hh _ (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
        have := card_erase_of_mem hz
        have := hyper_centre hv hz (erase_subset ..) hw
        omega
      exact fun _ hx => (hh _ hx).resolve_left (fun h => hz (h ▸ hx))
    obtain ⟨α,β,h,k,o⟩ := hyperbola hu (by omega)
    exact .inr (.inr ⟨_,_,_,_,o,o.trace hk (by omega)⟩)
  have := hb.outlier hp hout
  omega

theorem all (red : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) t (P : Finset ℂ), OrderBound K t →
      N≤P.card → 3*t+19≤P.card → General P → Over K P → (lines P).card≤2*P.card →
      ∃ F : PlaneMap, Model K (P.image F) := by
  obtain ⟨N,hN⟩ := red
  exact ⟨N,fun _ _ P hb hn ht hg hp hm => global hg hp hb ht hm (hN _ hg hn hm)⟩

end Directions.BandGap.Lift.Drop.Gram.Window
