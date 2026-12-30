/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleBanks

/-!
# Angles across opposite spokes and the total mass at disjoint gaps
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {r R₀ l h : ℝ} {ι : Type*} {J : Finset ι} {a₀ b₀ : ι → ℝ}

def banker (p x : ℂ) : Lex (ℝ × ℝ) := toLex (slope p x,x.re)

theorem banker_inj (hc : Rank.Projection.Clean X) (p : ℂ) :
    Set.InjOn (banker p) ↑X :=
  fun _ hx _ hy he => hc.sep hx hy (Prod.mk.inj (toLex.injective he)).2

theorem banker_le (he : banker p x ≤ banker p y) : slope p x ≤ slope p y :=
  (Prod.Lex.le_iff'.mp he).1

def leftBank (X : Finset ℂ) (p : ℂ) (r R₀ l h : ℝ) :=
  X.filter fun x => slope p x ≤ l ∧ (l-slope p x)*R₀ < (h-l)*r

def rightBank (Y : Finset ℂ) (p : ℂ) (r R₀ l h : ℝ) :=
  Y.filter fun y => h ≤ slope p y ∧ (slope p y-h)*R₀ < (h-l)*r

theorem left_bank (hp : 0 ≤ R₀) :
    Bank (banker p) X (leftBank X p r R₀ l h) := by
  refine ⟨filter_subset ..,?_⟩
  intro x hx y hy z hz hxz hzy
  refine mem_filter.mpr ⟨hz,(banker_le hzy).trans (mem_filter.mp hy).2.1,?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_left (banker_le hxz) _) hp)
    (mem_filter.mp hx).2.2

theorem interpolate (hr : 0 < r) (hl : l < h)
    (hx : r ≤ p.re-x.re ∧ p.re-x.re ≤ R₀)
    (hy : r ≤ y.re-p.re ∧ y.re-p.re ≤ R₀)
    (hx' : slope p x ≤ l ∧ (l-slope p x)*R₀ < (h-l)*r)
    (hy' : h ≤ slope p y ∧ (slope p y-h)*R₀ < (h-l)*r) :
    l < slope x y ∧ slope x y < h := by
  have hxp : x.re < p.re := by linarith [hx.1]
  have hpy : p.re < y.re := by linarith [hy.1]
  have hxy := hxp.trans hpy
  have h₁ := chord_equation hxp.ne
  rw [slope_symm] at h₁
  have h₂ := chord_equation hpy.ne
  have h₃ := chord_equation hxy.ne
  have hh₁ := mul_le_mul (show h-l ≤ slope p y-l by linarith [hy'.1]) hy.1 hr.le
    (by linarith [hy'.1] : 0 ≤ slope p y-l)
  have hh₂ := mul_le_mul (show h-l ≤ h-slope p x by linarith [hx'.1]) hx.1 hr.le
    (by linarith [hx'.1] : 0 ≤ h-slope p x)
  constructor
  · apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hxy.le)
    linarith only [h₁,h₂,h₃,hx'.2,hh₁,mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr hx'.1)]
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hxy.le)
  linarith only [h₁,h₂,h₃,hy'.2,hh₂,mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.mpr hy'.1)]

def inside (P : Finset ℂ) (l h : ℝ) :=
  (slopeSet P).filter fun s => s ∈ Set.Ioo l h

theorem cross_banks (hr : 0 < r) (hl : l < h) (hu : X ⊆ P) (hv : Y ⊆ P)
    (hx : ∀ x ∈ X, r ≤ p.re-x.re ∧ p.re-x.re ≤ R₀)
    (hy : ∀ y ∈ Y, r ≤ y.re-p.re ∧ y.re-p.re ≤ R₀) :
    Cross (leftBank X p r R₀ l h) (rightBank Y p r R₀ l h) (inside P l h) := by
  intro x hx' y hy'
  obtain ⟨hx',hlx⟩ := mem_filter.mp hx'
  obtain ⟨hy',hry⟩ := mem_filter.mp hy'
  have hxy : x.re < y.re := by linarith [(hx _ hx').1,(hy _ hy').1]
  exact ⟨hxy.ne,mem_filter.mpr ⟨slope_mem (hu hx') (hv hy') hxy,
    interpolate hr hl (hx _ hx') (hy _ hy') hlx hry⟩⟩

theorem gap_sum (hc : Rank.Projection.Clean P)
    (hr : 0 < r) (hR : r ≤ R₀) (hu : X ⊆ P) (hv : Y ⊆ P)
    (hx : ∀ x ∈ X, r ≤ p.re-x.re ∧ p.re-x.re ≤ R₀)
    (hy : ∀ y ∈ Y, r ≤ y.re-p.re ∧ y.re-p.re ≤ R₀)
    (hab : ∀ i ∈ J, a₀ i < b₀ i)
    (hg : (J : Set ι).PairwiseDisjoint (fun i => Set.Ioo (a₀ i) (b₀ i))) :
    ∑ i ∈ J, min (leftBank X p r R₀ (a₀ i) (b₀ i)).card
      (rightBank Y p r R₀ (a₀ i) (b₀ i)).card ≤ 20000*(lines P).card+X.card := by
  let G := fun i => inside P (a₀ i) (b₀ i)
  have hgp : (J : Set ι).PairwiseDisjoint G := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro t ht ht'
    exact Set.disjoint_left.mp (hg hi hj hij) (mem_filter.mp ht).2 (mem_filter.mp ht').2
  have hcx : Rank.Projection.Clean X := ⟨hc.sep.mono (coe_subset.mpr hu)⟩
  have hcy (i : ι) : Rank.Projection.Clean (rightBank Y p r R₀ (a₀ i) (b₀ i)) :=
    ⟨hc.sep.mono (coe_subset.mpr ((filter_subset ..).trans hv))⟩
  have h := bank_sum hcx (banker_inj hcx p) (fun i _ => left_bank (hr.le.trans hR))
    (fun i _ => hcy i) hgp (D':=slopeSet P) (fun _ _ => filter_subset ..)
    (fun i hi => cross_banks hr (hab i hi) hu hv hx hy)
  rw [card_lines]
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ card_image_le) _)

end Directions.BandGap.Lift.Angles
