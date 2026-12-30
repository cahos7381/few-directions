/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.NearHull
/-!
# Excluding off-ellipse completions under an admissible-order bound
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

/-- The bound can be the largest order in a fixed field, or the largest
order permitted by a degree budget. -/
def OrderBound (K : IntermediateField ℚ ℝ) (t : ℕ) : Prop :=
  ∀ r, Admissible K r → r≤t

theorem OrderBound.six (h : OrderBound K t) : 6≤t := h 6 (six_admissible K)

theorem OrderBound.outlier (h : OrderBound K t) (hp : Over K P)
    (ho : Outlying (P.image F) p r) : P.card≤t+3 := by
  have hc := ho.size_zero
  rw [card_image_of_injective _ F.injective] at hc
  have hh := ho.regular.size ho.pos
  by_cases hr : 4≤r
  · have ha := h r (orbit_admissible hp F (z:=-1) hr (by
      intro a ha
      apply codes_mono (show onCircle (P.image F) ⊆ P.image F from filter_subset ..)
      rw [ho.regular.dirs]
      exact mem_image.mpr ⟨a,ha,mul_comm ..⟩))
    omega
  have := h.six
  omega

/-- Uniform hypotheses covering both a single missing point and the range
of arbitrary samples with more than t+3 points and at least five savings. -/
structure Near (P : Finset ℂ) (t : ℕ) : Prop where
  centre : t+2 < 2*P.card ∨ 4*(lines P).card+t+8<8*P.card
  saving : (lines P).card+4≤2*P.card
  four : (lines P).card+4=2*P.card → t≤6 ∧ Odd P.card
  short : P.card≤t+3 → (lines P).card+7≤2*P.card

theorem Near.long (hn : t+3<P.card) (hm : (lines P).card+5≤2*P.card) :
    Near P t := ⟨by omega,by omega,by omega,by omega⟩

theorem Near.high (hn : 10^6≤P.card) (ht : t<2*s) (hs : 5≤s)
    (he : (lines P).card+s=2*P.card) : Near P t :=
  ⟨.inr (by omega),by omega,by omega,by omega⟩

theorem Near.third (hn : 10^6≤P.card) (ht : t<3*s) (hs : 5≤s)
    (he : (lines P).card+s=2*P.card) : Near P t :=
  ⟨by omega,by omega,by omega,by omega⟩

theorem Near.one (hn : 10^6≤P.card) (ht : 6≤t) (he : Even t)
    (hq : P.card+1=q*t) (hm : (lines P).card+t ≤ 2*(q*t)) : Near P t := by
  have hq' : 0<q := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at hq
    omega
  have h := Nat.le_mul_of_pos_left t hq'
  refine ⟨by omega,by omega,fun _ => ⟨by omega,?_⟩,by omega⟩
  have hv : Even (q*t) := he.mul_left _
  rw [←hq,Nat.even_iff] at hv
  rw [Nat.odd_iff]
  omega

theorem Near.above (h : Near P t) (hs : P⊆Q) (hm : (lines Q).card≤(lines P).card) :
    Near Q t := by
  have hc := card_le_card hs
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨by omega,by omega,?_,by intro hh;have := h4 (by omega);omega⟩
  intro he
  obtain ⟨ht,ho⟩ := h3 (by omega)
  exact ⟨ht,(show P.card=Q.card by omega) ▸ ho⟩

theorem Near.ellipse (h : Near P t) (hb : OrderBound K t) (hp : Over K P)
    (hg : General P) (hn : 10^6≤P.card)
    (ha : ∃ F : PlaneMap, Alternatives (P.image F)) : OnEllipse P := by
  have hm := h.saving
  have hf := h.centre
  have disc : EllipseOrCentre P → OnEllipse P := by
    intro he
    rcases he.cases with he|⟨p,hp',he⟩
    · exact he
    by_cases hc : (lines P).card+4=2*P.card
    · have ho := (h.four hc).2
      have := hb _ (pentagon_admissible hg hp hp' he (by omega) hc ho).2
      have := (h.four hc).1
      omega
    obtain ⟨j,r,hs,hl⟩ := centred_cyclic_five hg hp' he (by omega) (by omega)
    obtain ⟨_,hj,_,hv⟩ := hs.parameters
    have := hb _ (hp.pattern_order hs)
    have := Nat.mul_le_mul_right r hj
    have hu : (lines P).card+r=2*(j*r) := by rw [hl,dir_add hj]
    omega
  by_cases hl : P.card≤t+3
  · exact disc (seven_of_alternatives hg (h.short hl) ha)
  obtain ⟨F,hF⟩ := ha
  have hc := card_image_of_injective P F.injective
  have hm' := card_lines_affine F P
  have hg' := hg.image_affine F
  by_cases he : (lines P).card+4=2*P.card
  · rcases hF with hd|hr|hh|⟨p,r,ho⟩
    · exact disc ⟨F,fun _ hx => hd _ (mem_image_of_mem F hx)⟩
    · have ht := para_lower hr
      rw [←card_lines] at ht
      omega
    · have ht := hyperbola_even hg' (by omega) (by omega) hh
      rw [hc] at ht
      exact (Nat.not_even_iff_odd.mpr (h.four he).2 (even_iff_two_dvd.mpr ht)).elim
    exact (hl (hb.outlier hp ho)).elim
  rcases hF.five hg' (by omega) (by omega) with hd|⟨p,r,ho,_⟩
  · exact disc ⟨F,fun _ hx => hd _ (mem_image_of_mem F hx)⟩
  exact (hl (hb.outlier hp ho)).elim

def RoundAbove (P : Finset ℂ) (F : PlaneMap) : Prop :=
  ∀ Q, P⊆Q → General Q → (lines Q).card≤(lines P).card → UnitSet (Q.image F)

theorem Five.round_above (h : Five) :
    ∃ N, ∀ P : Finset ℂ, General P → N≤P.card →
      ∀ (K : IntermediateField ℚ ℝ) t, Over K P → OrderBound K t → Near P t →
      ∃ F, RoundAbove P F := by
  obtain ⟨N,hN⟩ := h
  refine ⟨max N (10^6),?_⟩
  intro P hg hn K t hp hb hu
  have hm := hu.saving
  obtain ⟨F,hF⟩ := hu.ellipse hb hp hg (by omega) (hN _ hg (by omega) (by omega))
  refine ⟨F,?_⟩
  intro Q hs hg' hm'
  have hc := card_le_card hs
  have he := (hu.above hs hm').ellipse hb (same_field hp hs hm') hg' (by omega)
    (hN Q hg' (by omega) (by omega))
  apply LinearBound.circle_determines (A:=P.image F) _ _ (he.onConic.image_affine F)
  · rw [Finset.inter_eq_right.mpr (image_mono _ hs),card_image_of_injective _ F.injective]
    omega
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact hF _ hx

end Directions.BandGap.Lift.Drop
