/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuEqualSum
public import Lift30.Torsion.FuMaxGraph

/-!
# A column of seven forces simultaneous antipodes
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

variable {s t : ℂ} {G : Form} {m : ℕ}

theorem wide_column (d : Chart A id (value F) m F G)
    (hs : Sign s) (ht : Sign t) (hc : (cell A id (value F) m s t).card = 3)
    (hb : (cell A id (value F) m (-s) t).card = 4) :
    ∃ x ∈ A, F.Holds (-x) (-value F x) := by
  have hm : 0 < m := by obtain ⟨k,hk⟩ := d.odd; omega
  have hh : 0 < 2*m := by omega
  let U := cell A id (value F) m s t
  let V := cell A id (value F) m (-s) t
  have hu : U ⊆ A := fun _ h => (mem_cell.mp h).1
  have hv : V ⊆ A := fun _ h => (mem_cell.mp h).1
  have hu' (x) (hx : x ∈ U) : x^m = s := (mem_cell.mp hx).2.1
  have hv' (x) (hx : x ∈ V) : x^m = -s := (mem_cell.mp hx).2.1
  have he (x) (hx : x ∈ U) := d.holds x (hu hx)
  have hg (x) (hx : x ∈ U) := d.transformed hx
  have hn := d.spare hs ht hb
  obtain ⟨z,hz,hz',hz''⟩ := hn.extra d.proper hm hc hs hu' he hg
  have h₀ : z ∉ U := fun h => sign_distinct hs (hz'.symm.trans (hu' _ h))
  have hl : 2 < A.card := by have := card_le_card hu; change U.card = 3 at hc; omega
  have hF := d.toSample.defined hh hl (roots_unit hh hz)
  have hG := hz'' _ hF
  have hZ := unit_ne (roots_unit hh hz)
  have h₁ : (insert z U).card = 4 := by rw [card_insert_of_notMem h₀]; exact congrArg (·+1) hc
  have h₂ (x) (hx : x ∈ insert z U) : (quartic F (G.scale s t)).eval x = 0 := by
    rcases mem_insert.mp hx with rfl|h
    · exact quartic_root hF hG
    exact quartic_root (he x h) (hg x h)
  have h₃ (x) (hx : x ∈ V) : (quartic F (G.scale (-s) t)).eval x = 0 :=
    quartic_root (d.holds x (hv hx)) (d.transformed hx)
  have hsum := opposite_sum hn.1 h₁ hb h₂ h₃
  rw [sum_insert h₀] at hsum
  rcases seven_opposite d.odd hz' hs hb hc hv' hu' hsum with h|h
  · have h' := d.transformed h
    rw [Form.scale_iff] at hG h'
    have eq : (-s)*z^2 = s*z^2 := d.moved.inject h' hG
    exact (sign_distinct hs (mul_right_cancel₀ (pow_ne_zero _ hZ) eq)).elim
  have h' := d.transformed h
  have he' : value F (-z)^2 = value F z^2 := by
    rw [Form.scale_iff,id_eq,neg_sq] at h'
    rw [Form.scale_iff] at hG
    exact mul_left_cancel₀ ht.ne (d.moved.unique h' hG)
  have he'' : value F (-z) = -value F z := by
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp he').resolve_left
    intro e
    have H : F.Holds (-z) (value F z) := e ▸ d.holds _ (hu h)
    exact hZ (neg_eq_self.mp (d.proper.inject H hF))
  exact ⟨-z, hu h, by rw [he'',neg_neg,neg_neg]; exact hF⟩

theorem seventh (d : Chart A id (value F) m F G) (ht : Sign t)
    (hc : (halfClass A (value F) m t).card = 7) :
    ∃ x ∈ A, F.Holds (-x) (-value F x) := by
  have h₁ : Sign 1 := Or.inl rfl
  have h₂ : Sign (-1) := Or.inr rfl
  have ha := d.four h₁ ht
  have hb := d.four h₂ ht
  have he := d.split t
  by_cases h : (cell A id (value F) m 1 t).card = 3
  · exact wide_column d h₁ ht h (by omega)
  exact wide_column d h₂ ht (by omega) (by rw [neg_neg]; omega)

theorem thirteen_antipodal (hm : Odd m) (hf : F.Proper) (hg : F.Mixed)
    (hc : (dom F (2*m)).card = 13) : ∃ x ∈ dom F (2*m), F.Holds (-x) (-value F x) := by
  obtain ⟨G,d⟩ := (graph_sample (h := 2*m) hf hg).chart hm (by omega)
  have he := cut (by obtain ⟨k,hk⟩ := hm; omega) d.hy
  have ha := d.seven (Or.inl rfl : Sign 1)
  have hb := d.seven (Or.inr rfl : Sign (-1))
  by_cases h : (halfClass (dom F (2*m)) (value F) m 1).card = 7
  · exact seventh d (Or.inl rfl) h
  exact seventh d (Or.inr rfl) (by omega)

end Directions.BandGap.Lift.Fu
