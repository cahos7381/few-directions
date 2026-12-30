/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuMobius

/-!
# The swapped chart in the equality case
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion
open scoped ComplexConjugate

variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {F G : Form} {h m : ℕ}

variable {u v : ℂ}

/-- The finite graph parametrised by its first coordinates. -/
def dom (F : Form) (h : ℕ) := (roots h).filter fun z => ∃ w ∈ roots h, F.Holds z w

def value (F : Form) (u : ℂ) := (F.c*u+F.d)/(F.a*u+F.b)

theorem value_eq (hf : F.Proper) (e : F.Holds u v) : value F u = v :=
  (div_eq_iff (hf.den e)).mpr (by rw [mul_comm v]; exact Eq.symm e)

theorem graph_sample (hf : F.Proper) (hm : F.Mixed) :
    Sample (dom F h) id (value F) h F := by
  have he (z) (hz : z ∈ dom F h) : value F z ∈ roots h ∧ F.Holds z (value F z) := by
    obtain ⟨w,hw,ha⟩ := (mem_filter.mp hz).2
    rw [value_eq hf ha]
    exact ⟨hw,ha⟩
  refine ⟨Function.injective_id.injOn,?_,fun _ hz => (mem_filter.mp hz).1,
    fun _ hz => (he _ hz).1,hf,hm,fun _ hz => (he _ hz).2⟩
  intro i hi j hj e
  exact hf.inject (he i hi).2 (by rw [e]; exact (he j hj).2)

theorem Sample.domain (d : Sample T x y h F) (hh : 0 < h) (hc : T.card = 14) :
    T.image x = dom F h := by
  apply eq_of_subset_of_card_le
  · apply image_subset_iff.mpr
    intro i hi
    exact mem_filter.mpr ⟨d.hx i hi,y i,d.hy i hi,d.holds i hi⟩
  rw [card_image_of_injOn d.hi, hc]
  exact fourteen (graph_sample d.proper d.mixed) hh

def reflect (F : Form) : Form := ⟨conj F.d,conj F.c,conj F.b,conj F.a⟩

theorem reflected_pair (e : F.Holds u v) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (reflect F).Holds u v := by
  unfold Form.Holds at e
  have h := congrArg (conj : ℂ → ℂ) e
  simp only [map_add,map_mul] at h
  simp only [reflect,Form.Holds]
  linear_combination -u*v*h + (conj F.a*v*conj v-conj F.c*v)*unit_conj hu +
    (conj F.a + conj F.b*u)*unit_conj hv

/-- A projectivity through three points of the unit circle with unit
images has no pole on that circle. -/
theorem Sample.den (d : Sample T x y h F) (hh : 0 < h) (hc : 2 < T.card)
    (hu : ‖u‖ = 1) : F.a*u+F.b ≠ 0 := by
  have ht : (reflect F).Top := by
    suffices F.d ≠ 0 ∨ F.c ≠ 0 by simpa [reflect,Form.Top] using this
    by_contra! he
    exact d.proper (by rw [he.1,he.2,mul_zero,mul_zero])
  have h := Form.compare d.hi d.hj ht hc d.holds (fun i hi =>
    reflected_pair (d.holds i hi) (roots_unit hh (d.hx i hi)) (roots_unit hh (d.hy i hi)))
  intro e
  have he := congrArg (conj : ℂ → ℂ) e
  simp only [map_add,map_mul,map_zero] at he
  apply d.proper.den (h u 0 ?_) e
  simp only [reflect,Form.Holds]
  linear_combination -u*he + (conj F.a)*unit_conj hu

theorem Sample.defined (d : Sample T x y h F) (hh : 0 < h) (hc : 2 < T.card)
    (hu : ‖u‖ = 1) : F.Holds u (value F u) := by
  unfold Form.Holds value
  rw [mul_div_cancel₀ _ (d.den hh hc hu)]

def swap (F : Form) : Form := ⟨F.a,-F.c,-F.b,F.d⟩

theorem swap_iff : (swap F).Holds v u ↔ F.Holds u v := by
  simp only [swap,Form.Holds]
  constructor <;> intro e <;> linear_combination e

theorem swap_proper (hf : F.Proper) : (swap F).Proper := by
  simpa [swap, Form.Proper, mul_comm F.b] using hf

theorem swap_mixed (hf : F.Mixed) : (swap F).Mixed := by
  simpa [swap, Form.Mixed, or_comm] using hf

theorem Chart.swap_chart (d : Chart T x y m F G) :
    Chart T y x m (swap F) (swap G) :=
  ⟨⟨d.hj,d.hi,d.hy,d.hx,swap_proper d.proper,swap_mixed d.mixed,
    fun _ hi => swap_iff.mpr (d.holds _ hi)⟩,d.odd,swap_proper d.moved,
    fun _ hi => swap_iff.mpr (d.power _ hi)⟩

theorem swap_cell (s t : ℂ) : cell T x y m s t = cell T y x m t s := by
  ext i
  simp only [mem_cell]
  tauto

theorem Chart.neighbour (d : Chart T x y m F G) (hc : T.card = 14) {s t : ℂ}
    (hs : Sign s) (ht : Sign t) (he : (cell T x y m s t).card = 3) :
    Spare F G m s t := by
  have h := cut (by obtain ⟨k,hk⟩ := d.odd; omega) d.hy
  have h₁ := d.seven (Or.inl rfl : Sign 1)
  have h₂ := d.seven (Or.inr rfl : Sign (-1))
  have h₃ := d.split t
  have h₄ : (halfClass T y m t).card = 7 := by rcases ht with rfl|rfl <;> omega
  apply d.spare hs ht
  rcases hs with rfl|rfl
  · omega
  rw [neg_neg]
  omega

theorem Chart.three (d : Chart T x y m F G) (hc : T.card = 14) :
    ∃ s t : ℂ, Sign s ∧ Sign t ∧ (cell T x y m s t).card = 3 := by
  have h := cut (by obtain ⟨k,hk⟩ := d.odd; omega) d.hy
  have h₁ := d.seven (Or.inl rfl : Sign 1)
  have h₂ := d.seven (Or.inr rfl : Sign (-1))
  have h₃ := d.split 1
  have h₄ := d.four (Or.inl rfl : Sign 1) (Or.inl rfl : Sign 1)
  have h₅ := d.four (Or.inr rfl : Sign (-1)) (Or.inl rfl : Sign 1)
  by_cases e : (cell T x y m 1 1).card = 3
  · exact ⟨1,1,Or.inl rfl,Or.inl rfl,e⟩
  exact ⟨-1,1,Or.inr rfl,Or.inl rfl,by omega⟩

end Directions.BandGap.Lift.Fu
