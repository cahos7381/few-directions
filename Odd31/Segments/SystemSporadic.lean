/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemSymmetric
public import Odd31.Segments.SystemAsymmetric

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Complete systems on the full list of 117 sporadic representatives. -/

variable {P Q : Finset ℂ}

theorem sporadic_obstruction_iff (h : Critical P) (hf : ¬ FourFamilies P) :
    ¬ HasCompleteSystem P ↔ SystemObstruction P := by
  refine ⟨fun hn => ?_,SystemObstruction.fails⟩
  obtain ⟨Q,hQ,F,he⟩ := sporadic_iff.mp ⟨h,hf⟩
  rcases List.mem_append.mp hQ with hQ|hQ
  · exact obstruction_of_catalogue (F:=F) (by rwa [he]) hn
  apply False.elim
  exact hn ((hasCompleteSystem_image_iff F).mp (he.symm ▸ asymmetric_system hQ))

theorem system_obstruction_iff :
    SystemObstruction P ↔ Critical P ∧ ¬FourFamilies P ∧ ¬HasCompleteSystem P := by
  refine ⟨fun h => ⟨h.sporadic.valid.1,h.sporadic.valid.2,h.fails⟩,?_⟩
  rintro ⟨h,hf,hn⟩
  exact (sporadic_obstruction_iff h hf).mp hn

theorem obstruction_sporadic (h : P ∈ systemObstructions) : P ∈ sporadics :=
  List.mem_append_left _ (obstruction_mem h)

theorem obstruction_classes :
    sporadicClasses (fun P => ¬HasCompleteSystem P) =
      ↑(systemObstructions.toFinset.image affineClass) := by
  ext A
  simp only [sporadicClasses,Set.mem_ofPred_eq,mem_coe,mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨P,h,hf,hn,rfl⟩
    obtain ⟨Q,hQ,F,rfl⟩ := (sporadic_obstruction_iff h hf).mp hn
    exact ⟨_,hQ,affineClass_image P F⟩
  rintro ⟨P,hP,rfl⟩
  obtain ⟨hc,hf,_,hn⟩ := obstruction_valid hP
  exact ⟨P,hc,hf,hn,rfl⟩

theorem obstruction_nodup : systemObstructions.Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply obstruction_pairwise.imp
  intro P Q h he
  apply h (AffineEquiv.refl ℝ ℂ)
  simpa using he

theorem sporadic_obstruction_count :
    (sporadicClasses (fun P => ¬HasCompleteSystem P)).ncard = 4 := by
  rw [obstruction_classes,Set.ncard_coe_finset,card_image_of_injOn,
    List.toFinset_card_of_nodup obstruction_nodup]
  · rfl
  exact sporadics_injective.mono fun _ hx =>
    List.mem_toFinset.mpr (obstruction_sporadic (List.mem_toFinset.mp hx))

theorem unique_obstruction (h : SystemObstruction P) :
    ∃! Q, Q ∈ systemObstructions ∧ ∃ F : PlaneMap, P.image F = Q := by
  obtain ⟨Q,hQ,hF⟩ := h
  refine ⟨Q,⟨hQ,hF⟩,?_⟩
  rintro R ⟨hR,hG⟩
  exact sporadics_injective (List.mem_toFinset.mpr (obstruction_sporadic hR))
    (List.mem_toFinset.mpr (obstruction_sporadic hQ))
    ((affineClass_eq.mpr hG).symm.trans (affineClass_eq.mpr hF))

end Directions.Critical
