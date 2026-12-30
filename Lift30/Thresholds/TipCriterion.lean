/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.TipDelete
/-!
# A finite cyclic test for the elliptic branch over every real subfield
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


theorem complete_unit (hu : UnitSet P) (ho : Over K P) (hs : 5≤s)
    (he : (lines P).card+s=2*P.card) :
    ∃ X r, Solid X K r ∧ P⊆X ∧ 2*X.card+s=2*P.card+r := by
  obtain ⟨r,k,hx,hl,hb,_⟩ := period_frame hu (by omega)
  have hr : 0<r := by omega
  rw [card_lines] at he hb
  have hseed := unit_seed hu (by omega) hr hx
  let X := Phase.lift r (P.image (·^r))
  have hsub : P⊆X := fun _ hz => (mem_lift hr).mpr (mem_image_of_mem _ hz)
  have hv : UnitSet X := hseed.unit.lifted hr
  have hi : codes X=codes P := hseed.codes_lift (fun _ hz => codes_unit hz) hx.periodic (by omega)
  have hc : 2*X.card=(codes P).card+r := hseed.population hr
  have h₁ : (codes X).card+r=2*X.card := by rw [hi,hc]
  have h₂ : Exact (codes X) r := by rwa [hi]
  have h₃ := codes_eq_square hv (by rw [hi];omega)
  have h₄ := full_codes hv (by rw [←h₃,hi];omega)
  have ht := exact_neg h₂
  rw [h₄,image_image] at ht
  simp only [Function.comp_def,neg_neg,image_id'] at ht
  have hp : Periodic X r := by
    intro c hc' z hz
    rw [show X=Phase.lift r (P.image (·^r)) from rfl,mem_lift hr,mul_pow,
      (mem_roots hr).mp hc',one_mul]
    exact (mem_lift hr).mp hz
  have ha : Admissible K r := by
    have hn := directions_pos (P:=P) (by omega)
    rw [card_lines] at hn
    exact ho.admissible (AffineEquiv.refl ℝ ℂ) (by omega) hx.periodic
      (by simp) (by rw [card_lines];omega)
  exact ⟨X,r,⟨hv,same_field ho hsub (by rw [card_lines,card_lines,hi]),ha,by omega,
    by omega,hp,ht,capped (by omega) h₄ h₂ h₁⟩,hsub,by omega⟩

/-- All but the first layer are complete polygons of order r*d. -/
def model (a g : ℂ) (r d k : ℕ) (A : Finset ℂ) :=
  (stack a g (r*d) k \ Directions.layer (r*d) a) ∪ expand a r A

/-- Apart from the finite test, the data consist of one admissible order,
a unit step in the corresponding coordinates, and the deletion count. -/
structure Description (P : Finset ℂ) (K : IntermediateField ℚ ℝ) (s : ℕ)
    (F : PlaneMap) (a g : ℂ) (r d k : ℕ) (A : Finset ℂ) : Prop where
  template : Template d A
  anchor : ‖a‖=1
  width : 0<k
  admissible : Admissible K (r*d)
  step : UnitStep K (r*d) g
  infinite : 2≤k → Aperiodic g
  large : s≤r
  balance : 2*((k-1)*d+A.card)*r+s=2*P.card+r
  sub : P.image F⊆model a g r d k A

theorem description_of_shape (o : Shape X K a g r h k E) (hp : P.image F⊆X)
    (he : 2*X.card+s=2*P.card+r) : ∃ d A, h=r*d ∧ Description P K s F a g r d k A := by
  obtain ⟨d,rfl⟩ := o.patch.divisor
  obtain ⟨A,ht,ha,hc⟩ := o.patch.project rfl
  have hv := card_le_card hp
  rw [card_image_of_injective _ F.injective] at hv
  refine ⟨d,A,rfl,ht,o.patch.anchor,o.width,o.admissible,o.step,o.infinite,by omega,?_,?_⟩
  · rw [o.point_count,hc] at he
    convert he using 2
    ring
  rw [model,←ha,←o.restored]
  exact hp

theorem Description.shape (o : Description P K s F a g r d k A) (hs : 5≤s) :
    Shape (model a g r d k A) K a g r (r*d) k (expand a r A) :=
  ⟨o.template.patch o.anchor (hs.trans o.large),o.admissible,o.step,o.width,o.infinite,rfl⟩

theorem Description.gap (o : Description P K s F a g r d k A) (hs : 5≤s) :
    2*(model a g r d k A).card+s=2*P.card+r := by
  rw [(o.shape hs).point_count,o.template.count o.anchor (by have := o.large;omega)]
  convert o.balance using 2
  ring

theorem Description.result (o : Description P K s F a g r d k A) (hs : 5≤s) :
    OnEllipse P ∧ Over K P ∧ (lines P).card+s=2*P.card := by
  have hu : OnEllipse P := ⟨F,fun _ hx => (o.shape hs).unit _ (o.sub (mem_image_of_mem _ hx))⟩
  exact ⟨hu,((o.shape hs).realize o.sub (by omega) (o.gap hs)).2⟩

/-- No asymptotics, bound on the field, or hypothesis on the number of layers. -/
theorem elliptic_iff (hs : 5≤s) :
    OnEllipse P ∧ Over K P ∧ (lines P).card+s=2*P.card ↔
      ∃ F a g r d k A, Description P K s F a g r d k A := by
  constructor
  · rintro ⟨⟨F,hF⟩,hp,he⟩
    have hu : UnitSet (P.image F) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact hF _ hx
    obtain ⟨X,r,ho,hsub,hx⟩ := complete_unit hu (over_image hp F) hs
      (by rw [card_lines_affine,card_image_of_injective _ F.injective];exact he)
    rw [card_image_of_injective _ F.injective] at hx
    obtain ⟨a,g,h,k,E,o⟩ := ho.shape
    obtain ⟨d,A,_,hd⟩ := description_of_shape o hsub hx
    exact ⟨F,a,g,r,d,k,A,hd⟩
  rintro ⟨_,_,_,_,_,_,_,o⟩
  exact o.result hs

end Directions.BandGap.Lift.Drop.Tips

