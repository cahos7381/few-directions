/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.FamilySeparate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {x y z u v : ℂ} {F G : PlaneMap}
  {A B A' B' : Finset ℝ} {a b q t : ℝ} {m n r s i j l : ℕ}

namespace FamilyKey

structure Axis (P : Finset ℂ) (v : ℂ) (A : Finset ℝ) : Prop where
  ne : v ≠ 0
  pos : Pos A
  test : ∀ t : ℝ, t ≠ 0 → (t • v ∈ P ↔ |t| ∈ A)

theorem axis_of_model (hA : Pos A) (hQ : ∀ z ∈ Q, 0 < z.im) :
    Axis (Critical.model A Q) 1 A where
  ne := one_ne_zero
  pos := hA
  test t ht := by
    constructor
    · intro hx
      rcases mem_model.mp hx with he|⟨x,hx,he⟩|⟨x,hx,he⟩|hx|hx
      · exact (smul_ne_zero ht one_ne_zero he).elim
      · rw [(smul_left_inj one_ne_zero).mp he,abs_of_pos (hA _ hx)]
        exact hx
      · rw [smul_neg,←neg_smul] at he
        rw [(smul_left_inj one_ne_zero).mp he,abs_neg,abs_of_pos (hA _ hx)]
        exact hx
      · have := hQ _ hx
        simp at this
      have := hQ _ hx
      simp at this
    intro hx
    have hm := arm_mem Q hx
    rcases ht.lt_or_gt with ht|ht
    · rw [abs_of_neg ht,neg_smul] at hm
      have hh := neg_doubled hm
      rw [neg_neg] at hh
      exact hh
    rwa [abs_of_pos ht] at hm

theorem axis_of_axes (A : Finset ℝ) (hB : Pos B) :
    Axis (axesModel A B) I B where
  ne := I_ne_zero
  pos := hB
  test t ht := by
    constructor
    · intro hx
      rcases mem_model.mp hx with he|⟨x,_,he⟩|⟨x,_,he⟩|hx|hx
      · exact (smul_ne_zero ht I_ne_zero he).elim
      · exact (ht (by simpa using congrArg Complex.im he)).elim
      · exact (ht (by simpa using congrArg Complex.im he)).elim
      · obtain ⟨x,hx,he⟩ := mem_shaft.mp hx
        rw [(smul_left_inj I_ne_zero).mp he,abs_of_pos (hB _ hx)]
        exact hx
      obtain ⟨x,hx,he⟩ := mem_shaft.mp hx
      rw [←neg_smul] at he
      rw [←abs_neg,(smul_left_inj I_ne_zero).mp he,abs_of_pos (hB _ hx)]
      exact hx
    intro hx
    have hm : |t| • I ∈ axesModel A B :=
      outer_mem A (mem_shaft.mpr ⟨_,hx,rfl⟩)
    rcases ht.lt_or_gt with ht|ht
    · rw [abs_of_neg ht,neg_smul] at hm
      have hh := neg_doubled hm
      rw [neg_neg] at hh
      exact hh
    rwa [abs_of_pos ht] at hm

theorem Axis.mem_one (ha : Axis P u A) (hh : 1 ∈ A) : u ∈ P := by
  simpa using (ha.test 1 one_ne_zero).mpr (by simpa using hh)

theorem Axis.scale (ha : Axis P u A) (hb : Axis Q v B) (hh : Match P Q F)
    (ht : F u = t • v) : ∀ a : ℝ, a ≠ 0 → (|a| ∈ A ↔ |a| * |t| ∈ B) := by
  intro a hn
  have hp : t ≠ 0 := by
    intro he
    apply hh.ne ha.ne
    rw [ht,he,zero_smul]
  rw [←ha.test _ hn,←hh.mem_iff,hh.smul,ht,smul_smul,hb.test _ (mul_ne_zero hn hp),abs_mul]

theorem Axis.unique (ha : Axis P u A) (hb : Axis Q v B) (hh : Match P Q F)
    (ht : F u = t • v) (he : |t| = 1) : A = B := by
  have h (a : ℝ) (hp : 0 < a) : a ∈ A ↔ a ∈ B := by
    simpa [abs_of_pos hp,he] using ha.scale hb hh ht a hp.ne'
  ext a
  exact ⟨fun h₁ => (h _ (ha.pos _ h₁)).mp h₁,fun h₂ => (h _ (hb.pos _ h₂)).mpr h₂⟩

structure Based (A : Finset ℝ) : Prop where
  one : 1 ∈ A
  min : ∀ x ∈ A, 1 ≤ x

theorem Based.pos (hA : Based A) : Pos A :=
  fun _ h => zero_lt_one.trans_le (hA.min _ h)

theorem based_unit : Based {1} := ⟨by simp,by simp⟩

theorem based_powers (hq : 1 < q) (hm : 0 < m) : Based (powers q m) := by
  refine ⟨mem_image.mpr ⟨0,mem_range.mpr hm,pow_zero _⟩,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact one_le_pow₀ hq.le

theorem Axis.based_unique (ha : Axis P u A) (hb : Axis Q v B) (hh : Match P Q F)
    (ht : F u = t • v) (hA : Based A) (hB : Based B) : A = B := by
  have hp : t ≠ 0 := by
    intro he
    apply hh.ne ha.ne
    rw [ht,he,zero_smul]
  have h₁ : |t| ∈ B := by
    simpa using (ha.scale hb hh ht 1 one_ne_zero).mp (by simpa using hA.one)
  have h₂ : |t|⁻¹ ∈ A := by
    have he := ha.scale hb hh ht t⁻¹ (inv_ne_zero hp)
    rw [abs_inv,inv_mul_cancel₀ (abs_ne_zero.mpr hp)] at he
    exact he.mpr hB.one
  exact ha.unique hb hh ht ((hB.min _ h₁).antisymm
    ((one_le_inv₀ (abs_pos.mpr hp)).mp (hA.min _ h₂))).symm

end FamilyKey

end Directions.Critical
