/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.FamilyAxis

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {x y z u v : ℂ} {F G : PlaneMap}
  {A B A' B' : Finset ℝ} {a b q t : ℝ} {m n r s i j l : ℕ}

namespace FamilyKey

theorem axes_line (hx : x ∈ axesModel A B) :
    (∃ t : ℝ, x = t • (1:ℂ)) ∨ ∃ t : ℝ, x = t • I := by
  rcases axes_case hx with he|he
  · right
    exact ⟨x.im,by apply Complex.ext <;> simp [he]⟩
  exact Or.inl ⟨x.re,by apply Complex.ext <;> simp [he]⟩

theorem axes_unique (h : Match (axesModel A B) (axesModel A' B') F)
    (hA : Based A) (hB : Based B) (hA' : Based A') (hB' : Based B') :
    A = A' ∧ B = B' ∨ A = B' ∧ B = A' := by
  have hx : Axis (axesModel A B) 1 A := axis_of_model hA.pos (positive_shaft hB.pos)
  have hy := axis_of_axes A hB.pos
  have hx' : Axis (axesModel A' B') 1 A' := axis_of_model hA'.pos (positive_shaft hB'.pos)
  have hy' := axis_of_axes A' hB'.pos
  rcases axes_line (h.mem (hx.mem_one hA.one)) with ⟨u,hu⟩|⟨u,hu⟩ <;>
    rcases axes_line (h.mem (hy.mem_one hB.one)) with ⟨v,hv⟩|⟨v,hv⟩
  · exact (h.det_ne (by rw [hu,hv];simp [det])).elim
  · exact Or.inl ⟨hx.based_unique hx' h hu hA hA',hy.based_unique hy' h hv hB hB'⟩
  · exact Or.inr ⟨hx.based_unique hy' h hu hA hB',hy.based_unique hx' h hv hB hA'⟩
  exact (h.det_ne (by rw [hu,hv];simp [det])).elim

theorem pencil_unique (h : Match (axesModel A {1}) (axesModel A' {1}) F)
    (hA : Based A) (hA' : Based A') : A=A' := by
  rcases axes_unique h hA based_unit hA' based_unit with ⟨he,_⟩|⟨he,hf⟩
  · exact he
  exact he.trans hf

theorem pencil_no_cross (h : Match (axesModel A {1}) (axesModel (powers q m) (powers q n)) F)
    (hA : Based A) (hq : 1<q) (hm : 2≤m) (hn : 2≤n) : False := by
  rcases axes_unique h hA based_unit (based_powers hq (by omega)) (based_powers hq (by omega))
    with ⟨_,he⟩|⟨_,he⟩ <;> have he' := congrArg Finset.card he <;>
      rw [card_singleton,powers_card hq] at he' <;> omega

theorem powers_compare (hq : 1 < q) (ht : 1 < t) (hm : 2 ≤ m)
    (he : powers q m = powers t n) : t ≤ q := by
  have hx : q ∈ powers t n := he ▸ mem_image.mpr ⟨1,mem_range.mpr hm,pow_one _⟩
  obtain ⟨i,_,hh⟩ := mem_image.mp hx
  have hi : 1 ≤ i := by
    by_contra! hi
    rw [show i=0 by omega,pow_zero] at hh
    exact hq.ne hh
  simpa only [pow_one,hh] using pow_le_pow_right₀ ht.le hi

theorem cross_unique {m' n' : ℕ}
    (h : Match (axesModel (powers q m) (powers q n)) (axesModel (powers t m') (powers t n')) F)
    (hq : 1 < q) (hm : 2 ≤ m) (hn : m ≤ n)
    (ht : 1 < t) (hm' : 2 ≤ m') (hn' : m' ≤ n') :
    q=t ∧ m=m' ∧ n=n' := by
  rcases axes_unique h (based_powers hq (by omega)) (based_powers hq (by omega))
    (based_powers ht (by omega)) (based_powers ht (by omega)) with ⟨ha,hb⟩|⟨ha,hb⟩
  all_goals
    have ha' := congrArg Finset.card ha
    have hb' := congrArg Finset.card hb
    rw [powers_card hq,powers_card ht] at ha' hb'
    exact ⟨le_antisymm (powers_compare ht hq (by omega) ha.symm) (powers_compare hq ht hm ha),
      by omega,by omega⟩

end FamilyKey

end Directions.Critical
