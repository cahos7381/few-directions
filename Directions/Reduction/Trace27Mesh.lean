module

public import Directions.Reduction.Trace27RadialBand

/-!
# Rational partition of a single ray into reciprocal-radius intervals
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

variable {ρ : Measure (ℝ × ℝ)} {ν : Measure ℝ} {s k : ℝ} {X Y : Set ℝ}

theorem Horizon.lower (hx : Horizon X) (t : ℚ) : Horizon (X ∩ Iic (t:ℝ)) := by
  rcases hx with rfl|⟨a,b,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  · rw [univ_inter]
    exact Or.inr (Or.inr (Or.inl ⟨t,rfl⟩))
  · refine Or.inr (Or.inl ⟨a,min b t,?_⟩)
    simp only [Ioc_inter_Iic,Rat.cast_min]
  · refine Or.inr (Or.inr (Or.inl ⟨min a t,?_⟩))
    simp only [Iic_inter_Iic,Rat.cast_min]
  · exact Or.inr (Or.inl ⟨a,t,Ioi_inter_Iic⟩)

theorem Horizon.upper (hx : Horizon X) (t : ℚ) : Horizon (X ∩ Ioi (t:ℝ)) := by
  rcases hx with rfl|⟨a,b,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  · rw [univ_inter]
    exact Or.inr (Or.inr (Or.inr ⟨t,rfl⟩))
  · refine Or.inr (Or.inl ⟨max a t,b,?_⟩)
    simp only [Ioc_inter_Ioi,Rat.cast_max]
  · exact Or.inr (Or.inl ⟨t,a,Iic_inter_Ioi⟩)
  · refine Or.inr (Or.inr (Or.inr ⟨max a t,?_⟩))
    simp only [Ioi_inter_Ioi,Rat.cast_max]

def SingleRay (X : Set ℝ) : Prop := (∀ x ∈ X, x < 0) ∨ (∀ x ∈ X, 0 < x)

theorem SingleRay.subset (h : SingleRay X) (hy : Y ⊆ X) : SingleRay Y :=
  h.imp (fun hn x hx => hn x (hy hx)) (fun hp x hx => hp x (hy hx))

theorem SingleRay.ne (h : SingleRay X) (x : ℝ) (hx : x ∈ X) : x ≠ 0 :=
  h.elim (fun hn => (hn x hx).ne) (fun hp => (hp x hx).ne')

theorem mask_partition (X : Set ℝ) (c : ℝ) :
    X = (X ∩ Iic c) ∪ (X ∩ Ioi c) ∧ Disjoint (X ∩ Iic c) (X ∩ Ioi c) := by
  constructor
  · rw [← inter_union_distrib_left,Iic_union_Ioi,inter_univ]
  · exact disjoint_left.mpr fun _ hh hh' => not_lt_of_ge hh.2 hh'.2

theorem reciprocal_split (hx : Horizon X) (hr : SingleRay X) (c : ℚ)
    (hc : 0 < (c:ℝ)) :
    ∃ Y Z : Set ℝ, X = Y ∪ Z ∧ Disjoint Y Z ∧ Horizon Y ∧ Horizon Z ∧
      (∀ y ∈ Y, |y|⁻¹ ≤ (c:ℝ)) ∧ (∀ z ∈ Z, (c:ℝ) ≤ |z|⁻¹) := by
  rcases hr with hn|hp
  · let t := -c⁻¹
    have ht : (t:ℝ) = -(c:ℝ)⁻¹ := by simp [t]
    obtain ⟨he,hd⟩ := mask_partition X t
    refine ⟨_,_,he,hd,hx.lower t,hx.upper t,?_,?_⟩
    · intro x h
      have hm := hn x h.1
      have hu : x ≤ (t:ℝ) := h.2
      rw [inv_le_comm₀ (abs_pos.mpr hm.ne) hc,abs_of_neg hm]
      linarith only [ht,hu]
    · intro x h
      have hm := hn x h.1
      have hu : (t:ℝ) < x := h.2
      rw [le_inv_comm₀ hc (abs_pos.mpr hm.ne),abs_of_neg hm]
      linarith only [ht,hu]
  · let t := c⁻¹
    have ht : (t:ℝ) = (c:ℝ)⁻¹ := by simp [t]
    obtain ⟨he,hd⟩ := mask_partition X t
    rw [union_comm] at he
    refine ⟨_,_,he,hd.symm,hx.upper t,hx.lower t,?_,?_⟩
    · intro x h
      have hm := hp x h.1
      have hu : (t:ℝ) < x := h.2
      rw [inv_le_comm₀ (abs_pos.mpr hm.ne') hc,abs_of_pos hm]
      linarith only [ht,hu]
    · intro x h
      have hm := hp x h.1
      have hu : x ≤ (t:ℝ) := h.2
      rw [le_inv_comm₀ hc (abs_pos.mpr hm.ne'),abs_of_pos hm]
      linarith only [ht,hu]

theorem TiltData.on_ray [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (ht : TiltData ρ s k ν) (hk : 0 ≤ k) (e : ℚ) (he : 0 < (e:ℝ))
    (n : ℕ) (hx : Horizon X) (hr : SingleRay X) (hb : ∀ x ∈ X, |x|⁻¹ ≤ n*(e:ℝ)) :
    ApproxTrace ρ s k ν (k*e) X := by
  induction n generalizing X with
  | zero =>
    have hu : X = ∅ := eq_empty_iff_forall_notMem.mpr fun x h =>
      not_lt_of_ge (hb x h) (by simpa using inv_pos.mpr (abs_pos.mpr (hr.ne x h)))
    rw [hu]
    exact approx_empty _ _ _ _ _
  | succ n ih =>
    have hu : ∀ x ∈ X, |x|⁻¹ ≤ n*(e:ℝ)+e := by
      simpa only [Nat.cast_succ,add_mul,one_mul] using hb
    by_cases hn : n = 0
    · subst n
      simp only [Nat.cast_zero,zero_mul] at hu
      exact ht.approx_band hk hx hr.ne le_rfl he.le
        (fun x h => ⟨inv_nonneg.mpr (abs_nonneg _),hu x h⟩)
    let c := (n:ℚ)*e
    have hc : (c:ℝ) = n*(e:ℝ) := by simp [c]
    have hp : 0 < (c:ℝ) := by rw [hc]; positivity
    obtain ⟨Y,Z,heq,hd,hy,hz,h₁,h₂⟩ := reciprocal_split hx hr c hp
    have hys : Y ⊆ X := heq.symm ▸ subset_union_left
    have hzs : Z ⊆ X := heq.symm ▸ subset_union_right
    rw [hc] at h₁ h₂ hp
    rw [heq]
    exact (ih hy (hr.subset hys) h₁).union
      (ht.approx_band hk hz (hr.subset hzs).ne hp.le he.le
        (fun z h => ⟨h₂ z h,hu z (hzs h)⟩)) hd hz.meas

end Trace
end Directions
