module

public import Directions.Reduction.FrostLayer

/-!
# Sharp discrete log truncation at moving sample points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Frost

open MeasureTheory Filter
open scoped Classical Topology
variable {X : Type*} {C α r t : ℝ}

section
variable [MeasurableSpace X] [MeasurableSingletonClass X]
  {d : X → ℝ} {A : Finset X}

def atoms (A : Finset X) : Measure X := ∑ x ∈ A, Measure.dirac x

instance atoms_finite (A : Finset X) : IsFiniteMeasure (atoms A) := by
  unfold atoms
  infer_instance

theorem atoms_apply (A : Finset X) (s : Set X) [DecidablePred (·∈s)] :
    (atoms A).real s = (A.filter (·∈s)).card := by
  rw [measureReal_def,atoms,sum_apply]
  have h : (∑ x ∈ A, Measure.dirac x s) = (A.filter (·∈s)).card := by
    rw [←sum_boole]
    simp [Measure.dirac_apply,Set.indicator]
  rw [h,ENNReal.toReal_natCast]

theorem atoms_integral (A : Finset X) (f : X → ℝ) :
    (∫ x, f x ∂atoms A) = ∑ x ∈ A, f x := by
  rw [atoms,integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp [integral_dirac]

theorem cutoff_sum (hd : Measurable d) (hp : ∀ x ∈ A, 0<d x)
    (hs : ∀ t : ℝ, 0<t → ((A.filter fun x => d x<t).card:ℝ) ≤ C*t^α)
    (ha : 0<α) (hr : 0<r) :
    ∑ x ∈ A, cutoff r (d x) ≤ C*(r^α/α) := by
  have hb : SmallBalls (atoms A) d C α := by
    intro t ht
    rw [atoms_apply]
    exact hs t ht
  have he : ∀ᵐ x ∂atoms A, 0<d x := by
    rw [atoms,ae_finsetSum_measure_iff]
    exact fun i hi => (ae_dirac_iff (measurableSet_lt measurable_const hd)).mpr (hp i hi)
  rw [←atoms_integral]
  exact (cutoff_control hd he hb ha hr).2

end

variable {P A : Finset ℂ} {z : ℂ} {d : ℂ → ℝ} {D : ℝ}

/-- The same convention as the finite directional power-law estimate. -/
def DiskCount (P : Finset ℂ) (C α : ℝ) : Prop :=
  ∀ z : ℂ, ∀ t : ℝ, 0 ≤ t →
    (((P.filter (fun p => ‖p-z‖ ≤ t)).card:ℝ)) ≤ max 1 (C * (P.card:ℝ) * t^α)

theorem count_without_pole (hs : DiskCount P C α) (hc : 0<C) (hz : z∈P) (ht : 0<t) :
    (((P.erase z).filter fun p => ‖p-z‖≤t).card:ℝ) ≤ C*P.card*t^α := by
  have hb := hs z t ht.le
  rw [filter_erase]
  have hm : z∈P.filter (fun p => ‖p-z‖≤t) := mem_filter.mpr ⟨hz,by simpa using ht.le⟩
  have he := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (card_erase_add_one hm)
  push_cast at he
  rcases le_max_iff.mp hb with h|h
  · exact (show (((P.filter fun p => ‖p-z‖≤t).erase z).card:ℝ) ≤ 0 by linarith).trans
      (by positivity)
  linarith

theorem count_distorted (hs : DiskCount P C α) (hc : 0<C) (hz : z∈P) (ha : A⊆P)
    (hD : 0<D) (hd : ∀ x : ℂ, ‖x-z‖ ≤ D*d x) (ht : 0<t) :
    (((A.erase z).filter fun p => d p<t).card:ℝ) ≤ (C*D^α)*P.card*t^α := by
  have hb := count_without_pole hs hc hz (mul_pos hD ht)
  rw [Real.mul_rpow hD.le ht.le] at hb
  have h : ((A.erase z).filter fun p => d p<t) ⊆
      ((P.erase z).filter fun p => ‖p-z‖≤D*t) := by
    intro p hp
    obtain ⟨hm,hl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨erase_subset_erase _ ha hm,
      (hd p).trans (mul_le_mul_of_nonneg_left hl.le hD.le)⟩
  exact (Nat.cast_le.mpr (card_le_card h)).trans (by linarith)

theorem finite_log_bound (hs : DiskCount P C α) (hc : 0<C) (hα : 0<α)
    (hz : z∈P) (ha : A⊆P) (hD : 0<D) (hd : ∀ x : ℂ, ‖x-z‖ ≤ D*d x)
    (hm : Measurable d) (hr : 0<r) :
    0 ≤ (∑ x ∈ A.erase z, cutoff r (d x)) ∧
    (∑ x ∈ A.erase z, cutoff r (d x)) ≤ (C*D^α)*P.card*(r^α/α) := by
  have hp (x) (hx : x∈A.erase z) : 0<d x := by
    have hh := (norm_pos_iff.mpr (sub_ne_zero.mpr (mem_erase.mp hx).1)).trans_le (hd x)
    exact pos_of_mul_pos_right hh hD.le
  exact ⟨sum_nonneg fun x hx => cutoff_nonneg (hp x hx),
    cutoff_sum hm hp (fun _ => count_distorted hs hc hz ha hD hd) hα hr⟩

theorem single_term {y : ℂ} (hs : DiskCount P C α) (hc : 0<C) (hα : 0<α)
    (hz : z∈P) (hy : y∈P) (hne : y≠z) (hD : 0<D)
    (hd : ∀ x : ℂ, ‖x-z‖ ≤ D*d x) (hm : Measurable d) (hr : 0<r) :
    cutoff r (d y) ≤ (C*D^α)*P.card*(r^α/α) := by
  have he := (finite_log_bound hs hc hα hz (singleton_subset_iff.mpr hy) hD hd hm hr).2
  rwa [erase_eq_of_notMem (by simp [Ne.symm hne]), sum_singleton] at he

def average (n : ℕ) (A : Finset ℂ) (f : ℂ → ℝ) := (∑ x ∈ A, f x) / n

def potential (n : ℕ) (A : Finset ℂ) (z : ℂ) (d : ℂ → ℝ) :=
  average n (A.erase z) (fun x => Real.log (d x))

theorem discrete_error (hs : DiskCount P C α) (hc : 0<C) (hα : 0<α)
    (hz : z∈P) (ha : A⊆P) (hD : 0<D) (hd : ∀ x : ℂ, ‖x-z‖ ≤ D*d x)
    (hm : Measurable d) (h0 : d z=0) (hr : 0<r) :
    |average P.card A (fun x => Real.log (max r (d x))) -
        potential P.card A z d| ≤ C*D^α*(r^α/α) + |Real.log r|/P.card := by
  have hn : 0<(P.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨z,hz⟩
  obtain ⟨h₀,h₁⟩ := finite_log_bound hs hc hα hz ha hD hd hm hr
  have h : |(∑ x ∈ A.erase z, Real.log (max r (d x))) -
      ∑ x ∈ A.erase z, Real.log (d x)| ≤ C*D^α*(r^α/α)*P.card := by
    unfold cutoff at h₀
    rw [←sum_sub_distrib,abs_of_nonneg h₀]
    exact h₁.trans_eq (by ring)
  unfold potential average
  rw [←sub_div,abs_div,abs_of_pos hn,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
  by_cases h' : z∈A
  · rw [←sum_erase_add _ _ h',h0,max_eq_left hr.le,add_sub_right_comm]
    exact (abs_add_le ..).trans (add_le_add_left h _)
  rw [erase_eq_of_notMem h'] at h ⊢
  exact h.trans (le_add_of_nonneg_right (abs_nonneg _))

end Frost

end Directions
