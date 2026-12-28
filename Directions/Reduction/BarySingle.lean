module

public import Directions.Reduction.BaryCommon

/-!
# Minimum columns with two endpoints have one common midpoint
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Bary

open scoped Classical
open Wiring Jet Polynomial
variable {P S A T : Finset ℂ} {x y z p q a b : ℂ} {t u d : ℝ}
  {n m k i j r : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

theorem two (hp : Regular P) (hn : 0 < P.card) (hs : 2*(lines P).card+3 < 3*P.card)
    (ht : t ∈ slopeSet P) (hc : (activeSet P t).card = 2) :
    Index P 1 := by
  let r := 3*P.card - (2*(lines P).card+3)
  have hr : Index P r := by rw [index_iff hp hn]; unfold r;omega
  have ho := order hp hr ht
  have he : r = 1 := by unfold r at *;omega
  rwa [← he]

theorem single_mean (hp : Regular P) (hn : 0 < P.card) (hs : 2*(lines P).card+3 < 3*P.card)
    (ht : t ∈ slopeSet P) (hu : u ∈ slopeSet P) (hne : x ≠ y) (hab : a ≠ b)
    (hc : activeSet P t = {x,y}) (hc' : activeSet P u = {a,b}) :
    x+y = a+b := by
  have h₁ : (activeSet P t).card = 2 := by simp [hc,hne]
  have h₂ : (activeSet P u).card = 2 := by simp [hc',hab]
  simpa [hc,hc',hne,hab] using common hp (two hp hn hs ht h₁) ht hu h₁ h₂

theorem minimum_set (hp : Regular P) (hr : Index P r) (ht : t ∈ slopeSet P)
    (hm : (activeSet P t).card = r+1) (hu : u ∈ slopeSet P)
    (hn : (activeSet P u).card = r+1) :
    (activeSet P t \ activeSet P u).card ≠ 1 := by
  intro h
  have hh : (activeSet P u \ activeSet P t).card = 1 := by
    exact (card_sdiff_comm (hn.trans hm.symm)).trans h
  obtain ⟨a,ha⟩ := card_eq_one.mp h
  obtain ⟨b,hb⟩ := card_eq_one.mp hh
  have he := common hp hr ht hu hm hn
  have hz := sum_inter_add_sum_sdiff (activeSet P t) (activeSet P u) (fun z => z)
  have hz' := sum_inter_add_sum_sdiff (activeSet P u) (activeSet P t) (fun z => z)
  rw [ha,sum_singleton,he] at hz
  rw [hb,sum_singleton,inter_comm] at hz'
  have eq := add_left_cancel (hz.trans hz'.symm)
  have hx := mem_sdiff.mp (show a ∈ activeSet P t \ activeSet P u by simp [ha])
  have hy := mem_sdiff.mp (show b ∈ activeSet P u \ activeSet P t by simp [hb])
  exact hx.2 (eq.symm ▸ hy.1)

end Bary

end Directions
