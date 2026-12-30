module

public import Directions.NearMinimum.LinearPrincipal
public import Directions.Occupancy.OrderedProducts
public import Directions.Occupancy.OrderCore
public import Directions.Occupancy.Circle

/-!
# The chord budget with a full set of exceptional pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

variable {P A B I : Finset ℂ} {a z D : ℕ} {f : ℂ → Prop}

theorem tight_loss (hi : a ≤ D) :
    8*(4*a*(z/(8*D)) + a*a*(z/(8*D^2))) ≤ 5*z := by
  have h₁ := Nat.mul_le_mul_right (z/(8*D)) hi
  have h₂ := Nat.mul_le_mul_right (z/(8*D^2)) (Nat.mul_le_mul hi hi)
  linarith only [h₁,h₂,Nat.div_mul_le_self z (8*D),Nat.div_mul_le_self z (8*D^2)]

theorem Intersections.strict_gain (h : Intersections A B D) (hd : 0 < D)
    (hg : General A) (hs : A ⊆ P) (hb : B ⊆ P \ A)
    (hi : I ⊆ B) (hu : Set.InjOn symmetry ↑I) (hc : I.card ≤ D) :
    11*(codes A).card + 16*I.card*A.card ≤ 16*(codes P).card := by
  let F (p : ℂ) := A.image (fan p)
  have he (p) (hp : p ∈ I) : p ∈ P ∧ p ∉ A := mem_sdiff.mp (hb (hi hp))
  have ht (p) (hp : p ∈ I) : (F p ∩ codes A).card ≤ (codes A).card/(8*D) := by
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact h.chord _ (hi hp)
  have ha (p) (hp : p ∈ I) : A.card ≤ (F p).card + (codes A).card/(8*D) :=
    (fan_loss hg (he p hp).2).trans (Nat.add_le_add_left (ht p hp) _)
  have hr (p) (hp : p ∈ I) (q) (hq : q ∈ I) (hn : p ≠ q) :
      (F p ∩ F q).card ≤ (codes A).card/(8*D^2) := by
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact h.double _ (hi hp) _ (hi hq) (fun he => hn (hu hp hq he))
  have hsub : codes A ∪ I.biUnion F ⊆ codes P := by
    refine union_subset (codes_mono hs) ?_
    intro d hh
    obtain ⟨p,hp,hh⟩ := mem_biUnion.mp hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    exact code_sub_mem (hs hx) (he _ hp).1 (fun h => (he _ hp).2 (h ▸ hx))
  linarith only [union_bound _ _ ha ht hr,card_le_card hsub,tight_loss (z := (codes A).card) hc]

theorem Principal.almost_full (g : Principal P A f D)
    (h : A.card+2*(D-1) ≤ P.card) :
    (((P \ A).erase 0).image symmetry).card = D-1 := by
  have hr := g.count
  have hc := pairs_card ((P \ A).erase 0)
  have he := card_sdiff_add_card_eq_card g.sub
  have he' : (P \ A).card ≤ ((P \ A).erase 0).card+1 := by rw [card_erase_eq_ite];split <;> omega
  omega

theorem Principal.chord_budget (g : Principal P A f D) (hd : 2 ≤ D)
    (hn : 9000000*D^7 ≤ P.card) (hm : (codes P).card ≤ D*P.card)
    (hf : (((P \ A).erase 0).image symmetry).card = D-1) :
    6000000*D^7 ≤ A.card ∧ 2*(codes A).card < 3*A.card ∧ f = (fun z => ‖z‖ = 1) := by
  have he := g.bound
  have h₁ : D ≤ D^7 := Nat.le_self_pow (by decide) _
  have h₂ : D^2 ≤ D^7 := Nat.pow_le_pow_right (by omega) (by decide)
  have ha : 6000000*D^7 ≤ A.card := by omega
  have hc := size_of_core g.gen g.sub hd ha (by omega) hm
  obtain ⟨I,hi,hu,hcos⟩ := representatives _ hf.ge
  have hh := (g.standard.intersections hc g.onCurve g.offCurve).strict_gain (by omega) g.gen
    g.sub (erase_subset ..) hi hu (by omega)
  have hD : I.card + 1 = D := by omega
  have hn' : P.card ≤ A.card+2*D := by omega
  have h : 11*(codes A).card ≤ 16*A.card + 32*D^2 := by
    linarith only [hh,hm,Nat.mul_le_mul_left D hn',congrArg (· * A.card) hD]
  have h' : 2*(codes A).card < 3*A.card := by omega
  refine ⟨ha,h',?_⟩
  rcases g.standard with h|h|h
  · exact h
  · subst f
    have := para_lower g.onCurve
    omega
  subst f
  have := hyper_lower g.onCurve
  omega

end LinearBound

end Directions
