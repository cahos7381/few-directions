/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.TipExpand
/-!
# Exact order of the square and arbitrary deletions
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Tips

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}


theorem moves_in_phase (hu : UnitSet Y) (hc : ∀ z∈Y, c*z∈Y) (hx : x∈Y) :
    Corona.phase (c*x)=Corona.phase x := by
  have hn := hu _ (hc _ hx)
  rw [norm_mul,hu _ hx,mul_one] at hn
  obtain ⟨y,hy,hm⟩ := exists_max_image Y Corona.phase ⟨x,hx⟩
  obtain ⟨z,hz,hl⟩ := exists_min_image Y Corona.phase ⟨x,hx⟩
  have h₁ := hm _ (hc _ hy)
  have h₂ := hl _ (hc _ hz)
  rw [Corona.phase_mul hn (hu _ hy)] at h₁
  rw [Corona.phase_mul hn (hu _ hz)] at h₂
  rw [Corona.phase_mul hn (hu _ hx)]
  linarith

theorem capped (hr : 5≤r) (hcod : codes X=(X*X).image (-·))
    (hor : Exact (codes X) r) (hsz : (codes X).card+r=2*X.card) :
    ∀ Y, X⊆Y → UnitSet Y → (Y*Y).card≤(X*X).card → Y⊆X := by
  intro Y hy hu hc
  have hb : (codes Y).card≤(codes X).card := by
    rw [hcod,card_image_of_injective _ neg_injective]
    exact (codes_le_square hu).trans hc
  have he := eq_of_subset_of_card_le (codes_mono hy) hb
  have ht : 2≤r := by have := hr;omega
  have hf := hor
  rw [he] at hf
  have hi := ellipse_capacity (show OnEllipse Y from ⟨AffineEquiv.refl ℝ ℂ,hu⟩)
    (by have := hr;omega : 4≤r) hor
    ((aligned_iff ht ht hf.periodic hor.periodic).mpr
      ⟨1,norm_one,.inl (by simp [he])⟩)
  rw [card_lines,hsz] at hi
  exact (eq_of_subset_of_card_le hy (by omega)).symm.subset

namespace Shape
variable (o : Shape X K a g r h k E)
include o

theorem square_unit : UnitSet (X*X) := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  rw [norm_mul,o.unit _ hx,o.unit _ hy,one_mul]

theorem exact : Exact (X*X) r := by
  by_cases hw : 2≤k
  · intro c
    refine ⟨?_,periodic_square o.periodic c⟩
    intro hc
    apply (o.patch.exact c).mp
    have hcut := o.cut hw
    have he := hcut.products
    rw [o.layer] at he
    have hf := hcut.frame.tip_square X
    rw [o.layer] at hf
    intro z hz
    have hx : z∈X*X := by rw [he];exact mem_union_right _ hz
    have hi := (moves_in_phase o.square_unit hc hx).trans
      (layer_phase hcut.frame.pos hcut.frame.square.anchor (hf hz))
    have hv := hc _ hx
    rw [he] at hv
    rcases mem_union.mp hv with ht|ht
    · obtain ⟨hu,hn⟩ := mem_sdiff.mp ht
      exact (hn ((hcut.frame.square.first_iff hu).mpr hi)).elim
    exact ht
  rw [o.single (by have := o.width;omega)]
  exact o.patch.exact

theorem over : Over K X := by
  have hn := unit_ne o.patch.anchor
  exact (step_over o.step o.admissible (multiplyBy a hn) k).mono o.sub

theorem coded : codes X=(X*X).image (-·) :=
  full_codes o.unit (by have := o.patch.large;have := o.balance;omega)

theorem order : Exact (codes X) r := by rw [o.coded];exact exact_neg o.exact

theorem size : (codes X).card+r=2*X.card := by
  rw [o.coded,card_image_of_injective _ neg_injective,o.balance]

theorem delete (hp : P⊆X) (hs : 3≤s) (he : 2*X.card+s=2*P.card+r) : codes P=codes X := by
  have hb := o.size
  have h₁ := o.patch.large
  have h₂ := o.patch.positive
  have hseed := unit_seed o.unit (by omega) h₂ o.order
  exact hseed.delete (fun _ hx => codes_unit hx) o.order.periodic h₂
    (by rw [o.periodic.fill h₂ o.unit];exact hp) (by omega)

theorem realize (hp : P.image F⊆X) (hs : 3≤s) (he : 2*X.card+s=2*P.card+r) :
    General P ∧ Over K P ∧ (lines P).card+s=2*P.card := by
  have hu : OnEllipse P := ⟨F,fun _ hx => o.unit _ (hp (mem_image_of_mem _ hx))⟩
  have hm := over_image (o.over.mono hp) F.symm
  rw [image_affine_symm] at hm
  refine ⟨hu.general,hm,?_⟩
  have hi := card_image_of_injective P F.injective
  rw [card_lines,←card_codes_affine F,o.delete hp hs (by omega)]
  have := o.size
  omega

theorem solid : Solid X K r := by
  have ha : Admissible K r := by
    obtain ⟨x,hx⟩ := o.patch.nonempty
    have hx' : x∈X := by rw [o.restored];exact mem_union_right _ hx
    refine orbit_admissible (z:=-(x*x)) o.over (AffineEquiv.refl ℝ ℂ)
      (by have := o.patch.large;omega) ?_
    intro w hw
    simp only [AffineEquiv.coe_refl,image_id]
    apply o.order.periodic _ hw
    rw [o.coded]
    exact mem_image_of_mem _ (mul_mem_mul hx' hx')
  refine ⟨o.unit,o.over,ha,o.patch.large,o.balance,o.periodic,o.exact,?_⟩
  exact capped o.patch.large o.coded o.order o.size

end Shape

end Directions.BandGap.Lift.Drop.Tips
