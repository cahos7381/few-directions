/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticPolygon

/-!
# Uniform end tests for proper packets of arbitrary period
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

theorem ProperFrame.inj (o : ProperFrame a g h k) (ha : ‖b‖=1) (ht : t≤2*k) :
    Set.InjOn (ellipsePt b g) (board h t) := by
  intro p hp v hv he
  obtain ⟨hip,hp'⟩ := board_mem.mp hp
  obtain ⟨hiv,hv'⟩ := board_mem.mp hv
  have hn := unit_ne ha
  have hg := unit_ne o.step
  unfold ellipsePt at he
  have eq := congrArg (·^h) he
  simp only [mul_pow,(mem_roots o.pos).mp hp',(mem_roots o.pos).mp hv',mul_one] at eq
  have hi := o.proper _ (hip.trans ht) _ (hiv.trans ht) (mul_left_cancel₀ (pow_ne_zero h hn) eq)
  rw [hi] at he
  exact Prod.ext hi (mul_left_cancel₀ (mul_ne_zero hn (pow_ne_zero _ hg)) he)

theorem ProperFrame.unit (o : ProperFrame a g h k) (hp : p∈board h k) :
    ‖ellipsePt a g p‖=1 := by
  simp [ellipsePt,o.anchor,o.step,roots_unit o.pos (board_mem.mp hp).2]

theorem ProperFrame.chart (o : ProperFrame a g h k) :
    Chart h k (ellipsePt a g) (ellipseLab a g) := by
  have hi := o.inj o.anchor (show k≤2*k by omega)
  have ha : ‖a^2‖=1 := by simp [o.anchor]
  refine ⟨o.pos,hi,fun _ hp _ hv he => o.inj ha le_rfl hp hv (neg_injective he),?_⟩
  intro p hp v hv hn
  rw [code_chord (o.unit hp) (o.unit hv) (fun h => hn (hi hp hv h))]
  simp only [ellipseLab,ellipsePt,combine,pow_add]
  ring

def Pattern (K : IntermediateField ℚ ℝ) (P : Finset ℂ) (M₀ : Mask) (h k : ℕ) : Prop :=
  (∃ a g, ProperFrame a g h k ∧ Compatible K h g ∧ P=M₀.image (ellipsePt a g)) ∨
    Geometry K P M₀ h k

def EndTest (M₀ : Mask) (h k s : ℕ) : Prop :=
  Boundary M₀ h k s ∨
    (k<depth h s ∧ (board h k\M₀).card+s≤h+2 ∧ (labelsOf M₀).card+s=2*M₀.card)

def Progression (K : IntermediateField ℚ ℝ) (P : Finset ℂ) (s : ℕ) : Prop :=
  ∃ h k M₀, M₀⊆board h k ∧ Pattern K P M₀ h k ∧ EndTest M₀ h k s

theorem end_iff (hh : 0<h) (hs : M₀⊆board h k) :
    EndTest M₀ h k s ↔ (board h k\M₀).card+s≤h+2 ∧ (labelsOf M₀).card+s=2*M₀.card := by
  constructor
  · rintro (hb|⟨_,hh,hl⟩)
    · exact ⟨hb.2.1,(boundary_iff hh hs hb.1 hb.2.1).mp hb⟩
    exact ⟨hh,hl⟩
  rintro ⟨hd,hl⟩
  rcases le_or_gt (depth h s) k with hk|hk
  · exact .inl ((boundary_iff hh hs hk hd).mpr hl)
  exact .inr ⟨hk,hd,hl⟩

theorem Pattern.data (o : Pattern K P M₀ h k) (hs : M₀⊆board h k) :
    0<h ∧ General P ∧ Over K P ∧ P.card=M₀.card ∧ (codes P).card=(labelsOf M₀).card := by
  rcases o with ⟨a,g,H,hc,rfl⟩|o
  · have hu : UnitSet (M₀.image (ellipsePt a g)) := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact H.unit (hs hp)
    have hp := image_mono (ellipsePt a g) hs
    rw [ellipse_image] at hp
    exact ⟨H.pos,hu.general,hc.over (unit_ne H.anchor) hp,H.chart.card hs,H.chart.count hs⟩
  exact ⟨o.pos,(o.valid hs).1,(o.valid hs).2,o.size hs,o.count hs⟩

theorem Pattern.progression (o : Pattern K P M₀ h k) (hs : M₀⊆board h k)
    (hm : (codes P).card+s=2*P.card) (hc : k*h+P.card≤(codes P).card+2) : Progression K P s := by
  obtain ⟨hh,_,_,hn,hl⟩ := o.data hs
  have hi := card_sdiff_add_card_eq_card hs
  rw [board_card hh,←hn,add_mul,one_mul] at hi
  exact ⟨_,_,_,hs,o,(end_iff hh hs).mpr ⟨by omega,by rwa [←hl,←hn]⟩⟩

theorem Progression.result (o : Progression K P s) :
    General P ∧ Over K P ∧ (codes P).card+s=2*P.card := by
  obtain ⟨h,k,M₀,hs,o,ht⟩ := o
  obtain ⟨hh,hg,hp,hn,hl⟩ := o.data hs
  exact ⟨hg,hp,by rw [hl,hn];exact ((end_iff hh hs).mp ht).2⟩

theorem Packet.progression (o : Packet P a g h k) (hu : UnitSet P) (hp : Over K P)
    (hn : 5≤P.card) (hm : (codes P).card+s=2*P.card) : Progression K P s := by
  have hs : P⊆(board h k).image (ellipsePt a g) := by rw [ellipse_image];exact o.sub
  have hg : Pattern K P (pullback P h k (ellipsePt a g)) h k :=
    .inl ⟨_,_,o.frame,o.compatible hu hp hn,(pullback_image hs).symm⟩
  exact hg.progression pullback_sub hm o.size

theorem Model.progression (o : Model K P) (hm : (codes P).card+s=2*P.card) : Progression K P s := by
  obtain ⟨h,k,M₀,hs,hg,hc⟩ := o.geometry
  exact Pattern.progression (.inr hg) hs hm hc

end Directions.BandGap.Lift.Drop.Gram.Window
