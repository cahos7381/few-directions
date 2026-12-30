/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalRepresentation
/-!
# Specializing the measurable projective construction to a stationary rank flow
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Function
open scoped Classical

namespace Directions.BandGap.Lift

open Rank Projective

namespace LocalRowLaw

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Flow Ω}
    {P : Ω → Profile} {K : IntermediateField ℚ ℝ}

theorem source (h : LocalRowLaw F μ P) : Source μ P := by
  obtain ⟨X,R,hX⟩ := h.represents
  exact hX.source

theorem contacts (h : LocalRowLaw F μ P) :
    ∀ᵐ ω ∂μ, ∀ t, active (P ω) t ↔ ∃ i k, F.Swap ω t i k := by
  obtain ⟨X,R,hX⟩ := h.represents
  filter_upwards [hX.contact] with ω hw t
  simp only [active,hw]

variable [IsFiniteMeasure μ]

theorem shift (h : LocalRowLaw F μ P) (t a : ℤ) :
    ∀ᵐ ω ∂μ, Shifted (P ω) (P (F.root ω t a)) t := by
  obtain ⟨X,R,hX⟩ := h.represents
  filter_upwards [h.contacts,(h.stationary.root t a).quasiMeasurePreserving.ae h.contacts,
    hX.motion h.stationary t a] with ω hp hq he
  refine ⟨fun j => ?_,he.1⟩
  rw [hp,hq]
  constructor
  · rintro ⟨i,k,hs⟩
    obtain ⟨i,rfl⟩ := (F.relabel ω t a).surjective i
    obtain ⟨k,rfl⟩ := (F.relabel ω t a).surjective k
    exact ⟨i,k,(F.swap_root ω t a j i k).mp hs⟩
  rintro ⟨i,k,hs⟩
  exact ⟨_,_,(F.swap_root ω t a j i k).mpr hs⟩

theorem zero (h : LocalRowLaw F μ P) : ∀ᵐ ω ∂μ, (P ω).T 0 = 0 := by
  filter_upwards [h.shift 0 0] with ω hw
  simpa only [Flow.root,F.time.zero,F.space.zero,zero_add,sub_self] using hw.clock 0

theorem space (h : LocalRowLaw F μ P) (hk : ∀ᵐ ω ∂μ, Known K (P ω)) (a : ℤ) :
    ∀ᵐ ω ∂μ, (∀ j, dir K (P (F.space.move a ω)) j = dir K (P ω) j) ∧
      transition K (P (F.space.move a ω)) = transition K (P ω) ∧
      ∃ c : K, c ≠ 0 ∧ ∀ i,
        point K (P (F.space.move a ω)) i = c • (point K (P ω) (i+a) - point K (P ω) a) := by
  obtain ⟨X,R,hX⟩ := h.represents
  filter_upwards [hk,(h.stationary.space a).quasiMeasurePreserving.ae hk,h.zero,
    h.shift 0 a,hX.motion h.stationary 0 a] with ω hp hq h₀ hs hm
  obtain ⟨b,hm⟩ := hm.2
  simp only [Flow.root,F.time.zero] at hs hm
  apply hp.space hq hs h₀ a
  intro i
  have he := hm.speed (i+a)
  have he' := hm.speed a
  have hf := hm.position (i+a)
  have hf' := hm.position a
  simp only [Flow.relabel_apply,F.initial,add_sub_cancel_right,sub_self,h₀,
    zero_mul,sub_zero] at he he' hf hf'
  ext <;> simp only [xy,Prod.fst_sub,Prod.snd_sub,he,he',hf,hf',add_sub_add_right_eq_sub]

theorem time (h : LocalRowLaw F μ P) (hk : ∀ᵐ ω ∂μ, Known K (P ω)) :
    ∀ᵐ ω ∂μ, (∀ j, Ray (dir K (P (F.time.pos ω)) j)
      (act (transition K (P ω)) (dir K (P ω) (1+j)))) ∧
      ∃ (c : K) (b : K × K), c ≠ 0 ∧ ∀ i,
        point K (P (F.time.pos ω)) (F.rank ω 1 i) =
          c • act (transition K (P ω)) (point K (P ω) i) + b := by
  obtain ⟨X,R,hX⟩ := h.represents
  filter_upwards [hk,(h.stationary.time 1).quasiMeasurePreserving.ae hk,
    h.shift 1 0,hX.motion h.stationary 1 0] with ω hp hq hs hm
  obtain ⟨b,hm⟩ := hm.2
  simp only [Flow.root,F.space.zero] at hs hm
  apply hp.time hq hs (F.rank ω 1)
  intro i
  have he := hm.speed
  have hf := hm.position
  simp only [Flow.relabel_apply,sub_zero] at he hf
  ext <;> simp only [xy,act_shear,Prod.fst_sub,Prod.snd_sub,he,hf]
  ring

theorem coordinates [NumberField K] (h : LocalRowLaw F μ P)
    (hk : ∀ᵐ ω ∂μ, Known K (P ω)) :
    LocalCoordinates F μ (fun ω => point K (P ω)) (fun ω => dir K (P ω))
      (fun ω => transition K (P ω)) := by
  obtain ⟨X,R,hX⟩ := h.represents
  refine ⟨fun i x => measurableSet_eq_fun (measurable_point h.source K i) measurable_const,
    fun j x => measurableSet_eq_fun (measurable_dir h.source K j) measurable_const,
    fun m => measurableSet_eq_fun (measurable_transition h.source K) measurable_const,
    Eventually.of_forall fun _ => point_zero _ _,hk.mono fun _ hw => hw.free,
    Eventually.of_forall fun _ => dir_ne _ _,?_,?_,?_,h.space hk,h.time hk⟩
  · filter_upwards [hk,hX.contact] with ω hw hc j i k hs
    obtain ⟨hne,rfl⟩ := (hc j i k).mp hs
    exact hw.read hne
  · filter_upwards [hk,h.contacts] with ω hw hc S hs hr
    rcases Set.eq_empty_or_nonempty S with he|⟨j,hj⟩
    · simp [he]
    apply (hw.input.calendar_finite ((P ω).T j)).subset
    intro k hk'
    exact hw.same_time ((hc _).mpr (hs _ hk')) ((hc _).mpr (hs _ hj)) (hr _ hk' _ hj)
  filter_upwards [h.contacts] with ω hc j
  obtain ⟨k,hk',he⟩ := dir_total K (P ω) j
  obtain ⟨i,l,h₁⟩ := (hc k).mp hk'
  exact ⟨k,i,l,h₁,he⟩

end LocalRowLaw
end Directions.BandGap.Lift
