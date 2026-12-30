/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankRays

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Recurrent spatial drift intervals from an invariant probability
-/

@[expose] public section
open Filter Function MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift.Rank

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω}

theorem recurrent (ht : MeasurePreserving T μ μ) {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, (∃ n : ℕ, T^[n] ω ∈ A) → ∃ᶠ n : ℕ in atTop, T^[n] ω ∈ A := by
  let S := ⋃ n : ℕ, T^[n] ⁻¹' A
  have hs : MeasurableSet S := MeasurableSet.iUnion fun n =>
    (ht.iterate n).measurable hA
  have hr : ∀ᵐ ω ∂μ, ∀ n : ℕ, ω ∈ S → T^[n] ω ∈ S := by
    apply ae_all_iff.mpr
    intro n
    have hsub : T^[n] ⁻¹' S ⊆ S := by
      intro ω hω
      obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hω
      exact Set.mem_iUnion.mpr ⟨m+n,by simpa only [Set.mem_preimage,iterate_add_apply] using hm⟩
    rw [ae_iff]
    have he : {ω | ¬(ω ∈ S → T^[n] ω ∈ S)} = S \ (T^[n] ⁻¹' S) := by ext; simp
    rw [he,measure_sdiff hsub ((ht.iterate n).measurable hs).nullMeasurableSet (measure_ne_top _ _),
      (ht.iterate n).measure_preimage hs.nullMeasurableSet,tsub_self]
  filter_upwards [hr] with ω hω hw
  apply frequently_atTop.mpr
  intro n
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp (hω n (Set.mem_iUnion.mpr hw))
  exact ⟨m+n,Nat.le_add_left ..,by rw [iterate_add_apply]; exact hm⟩

def Repeats (v : ℤ → ℝ) : Prop :=
  ∀ a b : ℚ, (∃ n : ℕ, (a:ℝ) < v n ∧ v n < (b:ℝ)) →
    ∃ᶠ i : ℤ in atTop, (a:ℝ) < v i ∧ v i < (b:ℝ)

theorem recurrent_drifts (ht : MeasurePreserving T μ μ) {V : Ω → ℝ} (hv : Measurable V) :
    ∀ᵐ ω ∂μ, ∀ v : ℤ → ℝ, (∀ n : ℕ, v n = V (T^[n] ω)) → Repeats v := by
  have ht' : ∀ᵐ ω ∂μ, ∀ a b : ℚ,
      (∃ n : ℕ, T^[n] ω ∈ V ⁻¹' Set.Ioo (a:ℝ) (b:ℝ)) →
      ∃ᶠ n : ℕ in atTop, T^[n] ω ∈ V ⁻¹' Set.Ioo (a:ℝ) (b:ℝ) :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => recurrent ht (hv measurableSet_Ioo)
  filter_upwards [ht'] with ω hω v he a b h
  obtain ⟨n,hn⟩ := h
  rw [he] at hn
  have hf := hω a b ⟨n,hn⟩
  apply frequently_atTop.mpr
  intro i
  obtain ⟨m,hm,hv⟩ := frequently_atTop.mp hf i.toNat
  exact ⟨m,by omega,by rw [he]; exact hv⟩

theorem ordered_three {f : ℕ → ℝ} (hi : Injective f) :
    ∃ x y z, f x < f y ∧ f y < f z := by
  rcases lt_or_gt_of_ne (hi.ne (show 0 ≠ 1 by decide)) with h|h
  · rcases lt_or_gt_of_ne (hi.ne (show 1 ≠ 2 by decide)) with h'|h'
    · exact ⟨0,1,2,h,h'⟩
    rcases lt_or_gt_of_ne (hi.ne (show 0 ≠ 2 by decide)) with h''|h''
    · exact ⟨0,2,1,h'',h'⟩
    exact ⟨2,0,1,h'',h⟩
  rcases lt_or_gt_of_ne (hi.ne (show 0 ≠ 2 by decide)) with h'|h'
  · exact ⟨1,0,2,h,h'⟩
  rcases lt_or_gt_of_ne (hi.ne (show 1 ≠ 2 by decide)) with h''|h''
  · exact ⟨1,2,0,h'',h'⟩
  exact ⟨2,1,0,h'',h⟩

theorem Repeats.interleaved {v : ℤ → ℝ} (h : Repeats v) (hv : Injective v) :
    Interleaved v := by
  have hi : Injective (fun n : ℕ => v n) := hv.comp Nat.cast_injective
  obtain ⟨x,y,z,hx,hy⟩ := ordered_three hi
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hx
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn hy
  obtain ⟨l,_,hl⟩ := exists_rat_btwn (sub_one_lt (v x))
  obtain ⟨r,hr,_⟩ := exists_rat_btwn (lt_add_one (v z))
  exact ⟨a,b,(h l a ⟨x,hl,ha⟩).mono (fun _ he => he.2),
    h a b ⟨y,ha',hb⟩,(h b r ⟨z,hb',hr⟩).mono (fun _ he => he.1)⟩

end Directions.BandGap.Lift.Rank
