/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.RepairRead
public import Power31.Limit.StepEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average Wiring

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {S : ℕ → Sheet B} {w : ℕ → Tail.Window} {g : ℕ → ℝ} {z u : ℤ → ℝ}
  {R : Set ℤ} {i k l t : ℤ}

private theorem bead_combine {a b c : ℂ} {r t : ℝ}
    (hb : a.im-b.im = (a.re-b.re)*t)
    (hc : a.im-c.im = (a.re-c.re)*t)
    (hr : c.re-a.re = r*(b.re-a.re)) :
    Rich.combine (1-r) r (a,b) = c := by
  apply Complex.ext
  · simp only [Rich.combine,Complex.add_re,Complex.smul_re,smul_eq_mul]
    linear_combination -hr
  simp only [Rich.combine,Complex.add_im,Complex.smul_im,smul_eq_mul]
  linear_combination hc - r*hb - t*hr

theorem NoAlgebraic.unreadable (hne : NoAlgebraic x S w)
    (h : RealRead x S w z u g)
    (ha : (system B).Swap x t i k) (hb : (system B).Swap x t i l)
    {r : ℝ} (hr : IsAlgebraic ℚ r) (h₀ : r ≠ 0) (h₁ : r ≠ 1)
    (he : ∀ᶠ n in atTop, frameV x S w z g l n - frameV x S w z g i n =
      r * (frameV x S w z g k n - frameV x S w z g i n)) : False := by
  obtain ⟨n,hn,hh,hp,hk,hl,he',hm⟩ :=
    ((hne t i k ha r hr h₀ h₁).and (h.pos.and ((h.data.observes.pos (hand x)).and
      ((h.data.swap ha).and ((h.data.swap hb).and (he.and (h.data.mem l))))))).exists
  have hg : edge (Slope S w) n (hand x) ≠ 0 := hp.ne'
  simp only [frameV,add_sub_add_left_eq_sub,←sub_div,←sub_mul,sub_sub_sub_cancel_right,
    ←mul_div_assoc] at he'
  have ht : Xcoord S w n l-Xcoord S w n i =
      r*(Xcoord S w n k-Xcoord S w n i) := by
    apply mul_right_cancel₀ hg
    rw [mul_assoc]
    exact (div_left_inj₀ hh.ne').mp he'
  apply hn
  have hc := bead_combine ((S n).meet_at (w n) hk) ((S n).meet_at (w n) hl) ht
  exact hc.symm ▸ hm

theorem Controlled.unique (hR : Controlled x z u R)
    (h : RealRead x S w z u g) (hne : NoAlgebraic x S w)
    (hi : Injective ((system B).speed x)) (hi' : i ∈ R) (hk : k ∈ R) (hl : l ∈ R)
    (ha : (system B).Swap x t i k) (hb : (system B).Swap x t i l) :
    k = l := by
  let p : R := ⟨i,hi'⟩
  let q : R := ⟨k,hk⟩
  let r : R := ⟨l,hl⟩
  let j : bandLabels x R := ⟨t,p,q,ha⟩
  have he : ∀ ⦃a b : R⦄, a ≠ b → ∃ m, bandEdge x R a b m := by
    intro a b h'
    have hs := h.model.regular.typical.moves.contacts (hi.ne
      (show a.val ≠ b.val from fun e => h' (Subtype.ext e)))
    exact ⟨⟨_,a,b,hs⟩,hs⟩
  obtain ⟨⟨W,M,hf⟩,hc⟩ := hR
  by_contra hkl
  have hqr : q ≠ r := fun e => hkl (congrArg Subtype.val e)
  obtain ⟨d,hd,h₀,h₁,he'⟩ := (h.draw hi R).forced_ratio hf he hc
    (show bandEdge x R p q j from ha) (show bandEdge x R p r j from hb) hqr
  exact hne.unreadable h ha hb hd h₀ h₁ he'

/-- Every triple can be captured in some common finite-velocity band. Only
triples of partners will actually be tested. -/
def BandCover (x : State B) (z u : ℤ → ℝ) : Prop :=
  ∀ i k l : ℤ, ∃ R, i ∈ R ∧ k ∈ R ∧ l ∈ R ∧ Controlled x z u R

theorem BandCover.unique (hc : BandCover x z u)
    (h : RealRead x S w z u g) (hne : NoAlgebraic x S w)
    (hi : Injective ((system B).speed x)) : (system B).UniquePartners x := by
  intro t i k l ha hb
  obtain ⟨R,hi',hk,hl,hR⟩ := hc i k l
  exact hR.unique h hne hi hi' hk hl ha hb

variable {P : ℕ → Finset ℂ} {D : ℕ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}

theorem Weak.exclude_of_bands (e : Weak h φ ν) (hl : SlowLines P D)
    (hc : ∀ᵐ x ∂(ν : Measure (State B)), Injective ((system B).speed x) →
      ∀ z u, Recovered x z u → BandCover x z u) :
    ∀ᵐ x ∂(ν : Measure (State B)), ¬Injective ((system B).speed x) := by
  apply e.exclude_injective
  filter_upwards [e.algebraic_readback hl,hc] with x hr hc' hi
  have h₃ : (system B).Three x :=
    ⟨0,1,2,hi.ne (by decide),hi.ne (by decide),hi.ne (by decide)⟩
  obtain ⟨_,_,z,u,_,_,_,hs,ha⟩ := hr h₃
  exact (hc' hi z u hs.model).unique hs.toRealRead ha hi

end Drawing
end Directions.BandGap.Lift.Rank.Wild
