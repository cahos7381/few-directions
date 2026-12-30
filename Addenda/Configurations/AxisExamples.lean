module

public import Addenda.Configurations.AxisRegimes
public import Directions.NearMinimum.TwinTest

/-!
# Both quadratic leading coefficients occur in every size
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

theorem restore (hh : 0 < h) (he : Even h) (hr : A ⊆ roots h) (ha : h ≤ A.card+1) :
    both A = roots h ∧ 2*(diameters A).card+h = 2*A.card := by
  have hf := double hh he hr
  have hl := card_le_card hf
  rw [card_roots hh] at hl
  have hu : A.card ≤ (both A).card := card_le_card subset_union_left
  have hd := diam_count (show 0 ∉ A from fun hx => unit_ne (roots_unit hh (hr hx)) rfl)
  rw [←imbalance_card,imbalance] at hd
  rw [Nat.even_iff] at he
  exact ⟨eq_of_subset_of_card_le hf (by rw [card_roots hh];omega),by omega⟩

theorem example_high (hn : 9 ≤ n) :
    ∃ P A : Finset ℂ, P.card = n ∧ General P ∧ A ⊆ P ∧ OnConic A ∧
      P.card = A.card+2 ∧ twoAway P ∧
      (lines P).card+6 = 2*n+2*(n%2) ∧ highBand (n-2) (count P 6) ∧
      count P 5 + 6*count P 6 + (n-2).choose 5 = n.choose 5 := by
  let h := n-2+n%2
  have hh : 0 < h := by unfold h;omega
  have he : Even h := by rw [Nat.even_iff];unfold h;omega
  have hl : 7 ≤ h := by unfold h;omega
  let u := Twin.pole h 1
  have hv : Twin.Valid h u := Twin.Admissible.valid (h := h) (r := 1)
    ⟨⟨by decide,by omega⟩,he,by decide,by omega⟩
  obtain ⟨A,hr,hc⟩ := exists_subset_card_eq (show n-2 ≤ (roots h).card by rw [card_roots hh];unfold h;omega)
  have ha : 7 ≤ A.card := by omega
  have hg : General (figure A u) := hv.general.mono (insert_subset_insert _ (insert_subset_insert _ hr))
  have hu : Phase.UnitSet A := fun _ hx => roots_unit hh (hr hx)
  have q := figure_pair hu hg hv.nz hv.off
  have ho := figure_out hu hv.off
  have ht := size hu hv.nz hv.off
  obtain ⟨htwo,hid,_⟩ := figures hu ha hg hv.nz hv.off
  obtain ⟨hb,hs⟩ := restore hh he hr (by unfold h;omega)
  have hy := OneLayer.of_dense hh hr (by unfold h;omega)
  have hm := Trim.lost (by omega) he hy hv.nz hv.off hv.general
    (by rw [hb,sdiff_self];simp)
  simp [hb] at hm
  have hj := hv.direction_count
  rw [hv.card] at hj
  refine ⟨figure A u,A,by omega,hg,Trim.sub ..,(q.full (by omega) ho).curve,ht,
    htwo,by unfold h at *;omega,?_,?_⟩
  · rw [←hc]
    have hd := edge_defect hh he hr hv.axis
    exact Numeric.two (by omega) (edge_cap q.zero _) (by unfold h at *;omega) q.overlap_cap
      (q.linear_old ha hh he hr hv.axis) (q.decompose ha ho)
  rwa [hc,show n-2+2=n by omega] at hid

end Trace

end Directions
