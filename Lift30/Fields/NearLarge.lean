/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.NearChart
/-!
# Complete classification above half the maximum admissible saving
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {p c b : ℂ} {k j l : ℕ}

open Turn.Petals Turn.Wheel

/-- A subset of a geometric progression of r-gons with a specified saving.
The number of missing points is forced by the last equality. -/
structure Fragment (P : Finset ℂ) (K : IntermediateField ℚ ℝ)
    (s q r : ℕ) (T : PlaneMap) (g : ℂ) : Prop where
  width : 0<q
  large : s≤r
  admissible : Admissible K r
  step : UnitStep K r g
  sub : P⊆chain T g r q
  balance : (2*q-1)*r+s=2*P.card

namespace Fragment

variable (h : Fragment P K s q r T g)
include h

theorem maximal (hb : OrderBound K t) (ht : t<2*s) : MaxOrder K r :=
  hb.maximal h.admissible (by have := h.large;omega)

theorem over : Over K P := (step_over h.step h.admissible T q).mono h.sub

theorem ellipse : OnEllipse P := by
  refine ⟨T.symm,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (h.sub hz)
  rw [AffineEquiv.symm_apply_apply]
  exact layers_unit (by have := h.admissible.1;omega) h.step.unit _ hx

theorem defect : 2*(q*r-P.card)+s=r := by
  have hb := h.balance
  have hh := Nat.le_mul_of_pos_left r (show 0<q by have := h.width;omega)
  have := h.large
  rw [Nat.sub_mul,one_mul,mul_assoc] at hb
  omega

theorem count (hb : OrderBound K t) (ht : t<2*s) (hs : 3≤s) :
    (lines P).card+s=2*P.card := by
  have hr := h.large
  have hq := h.width
  have hsub := image_mono T.symm h.sub
  rw [chain,image_affine_symm] at hsub
  have hc := card_le_card hsub
  rw [card_image_of_injective _ T.symm.injective] at hc
  by_cases hq' : q=1
  · subst q
    have hi : P.image T.symm⊆roots r := by
      intro x hx
      obtain ⟨i,hi,y,hy,rfl⟩ := mem_layers.mp (hsub hx)
      simpa only [show i=0 by omega,pow_zero,one_mul] using hy
    have he := h.balance
    norm_num at he
    have hu : 0<r := by omega
    rw [card_lines,←card_codes_affine T.symm,
      (OneLayer.of_dense hu hi (by rw [card_image_of_injective _ T.symm.injective];omega)).card hu]
    exact he
  have hw := (h.maximal hb ht).stack h.step (by omega : 2≤q)
  rw [hw.size] at hc
  have hx : Sample (P.image T.symm) g r q (q*r-P.card) := by
    refine ⟨hw.unit,hw.distinct,hw.width,by have := h.defect;omega,hsub,?_⟩
    rw [card_image_of_injective _ T.symm.injective]
    omega
  rw [card_lines,←card_codes_affine T.symm,hx.count,h.balance]

theorem same (hb : OrderBound K t) (ht : t<2*s) (hs : 5≤s) :
    lines P=lines (chain T g r q) := by
  have hw := (h.maximal hb ht).aperiodic h.step
  apply same_lines h.sub
  rw [chain_count T h.width (hs.trans h.large) h.step.unit hw]
  have := h.count hb ht (by omega)
  have := h.balance
  omega

theorem extend (hb : OrderBound K t) (ht : t<2*s) (hs : 5≤s)
    (hn : 2≤P.card) (hp : ∀ z∈P, PointOver K z) : Realizes K T g r := by
  have ha := h.maximal hb ht
  have hg : General (chain T g r q) := by
    apply OnEllipse.general
    refine ⟨T.symm,?_⟩
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [AffineEquiv.symm_apply_apply]
    exact layers_unit (by have := h.admissible.1;omega) h.step.unit _ hz
  have he : codes (chain T g r q)=codes P := by
    exact (eq_of_subset_of_card_le (codes_mono h.sub) (by
      rw [←card_lines,←card_lines,h.same hb ht (by omega)])).symm
  exact ha.extend h.step (hs.trans h.large) (by have := h.width;omega)
    (coordinates_of_directions hg h.sub he hn hp)

theorem trace [FiniteDimensional ℚ K] (hk : Module.finrank ℚ K≤d) (ht : cap d<2*s) :
    2*Module.finrank ℚ K=r.totient ∧ Parameter r g ∧
      ∀ w : ℂ, IsPrimitiveRoot w r → K=realCyclo w := by
  have he := large_period_degree hk h.admissible (lt_of_lt_of_le ht (Nat.mul_le_mul_left _ h.large))
  exact ⟨he,h.step.parameter h.admissible he,fun _ hw => trace_degree_eq h.admissible he hw⟩

end Fragment

theorem OrbitFill.fragment (h : OrbitFill P Q K q r F) (hp : Over K P)
    (hb : OrderBound K t) (ht : t<2*s) (hs : 5≤s)
    (he : (lines P).card+s=2*P.card) :
    ∃ T g, Fragment P K s q r T g ∧ Q=chain T g r q := by
  have hh := h.saving
  have hc := card_le_card h.hull.sub
  have hq : 0<q := by
    by_contra! hv
    have hl := h.size
    rw [Nat.eq_zero_of_le_zero hv,zero_mul] at hl
    omega
  have hu := h.pack (by omega) (h.maximal hb (by omega))
  obtain ⟨T,g,hg,hT⟩ := hu.chain (h.hull.over hp)
  refine ⟨T,g,⟨hq,by omega,h.admissible,hg,by rw [←hT];exact h.hull.sub,?_⟩,hT⟩
  rw [Nat.sub_mul,one_mul,mul_assoc,←h.size]
  omega

/-- Every point that can be added without a new direction belongs to one
canonical complete stack, and any subset of it can be added simultaneously. -/
theorem Five.fragments (h : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) t s, OrderBound K t → t<2*s → 5≤s →
      ∀ P : Finset ℂ, N≤P.card →
        (General P ∧ Over K P ∧ (lines P).card+s=2*P.card ↔
          ∃ q r T g, Fragment P K s q r T g) ∧
        (General P → Over K P → (lines P).card+s=2*P.card →
          ∃ q r T g, Fragment P K s q r T g ∧ Hull P (chain T g r q)) := by
  obtain ⟨N,hN⟩ := h.complete
  refine ⟨max N (10^6),?_⟩
  intro K t s hb ht hs P hn
  have hl (hg : General P) (hp : Over K P) (he : (lines P).card+s=2*P.card) :
      ∃ q r T g, Fragment P K s q r T g ∧ Hull P (chain T g r q) := by
    obtain ⟨Q,q,r,F,hf⟩ := hN P hg (by omega) K t hp hb (Near.high (by omega) ht hs he)
    obtain ⟨T,g,hg',rfl⟩ := hf.fragment hp hb ht hs he
    exact ⟨q,r,T,g,hg',hf.hull⟩
  refine ⟨⟨?_,?_⟩,hl⟩
  · rintro ⟨hg,hp,he⟩
    obtain ⟨q,r,T,g,hg',-⟩ := hl hg hp he
    exact ⟨q,r,T,g,hg'⟩
  rintro ⟨q,r,T,g,hf⟩
  exact ⟨hf.ellipse.general,hf.over,hf.count hb ht (by omega)⟩

theorem Five.bounded_fragments (h : Five) :
    ∃ N, ∀ (P : Finset ℂ) (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K],
      General P → Over K P → N≤P.card → ∀ d s, Module.finrank ℚ K≤d →
        cap d<2*s → 5≤s → (lines P).card+s=2*P.card →
          ∃ q r T g, Fragment P K s q r T g ∧ Hull P (chain T g r q) ∧
            2*Module.finrank ℚ K=r.totient ∧ Parameter r g ∧
              ∀ w : ℂ, IsPrimitiveRoot w r → K=realCyclo w := by
  obtain ⟨N,hN⟩ := h.fragments
  refine ⟨N,?_⟩
  intro P K _ hg hp hn d s hk ht hs he
  have hb : OrderBound K (cap d) := fun _ ha => (admissible_eligible hk ha).le_cap
  obtain ⟨q,r,T,g,hf,hh⟩ := (hN K _ _ hb ht hs P hn).2 hg hp he
  exact ⟨q,r,T,g,hf,hh,hf.trace hk ht⟩

end Directions.BandGap.Lift.Drop
