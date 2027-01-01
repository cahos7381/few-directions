/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Invariant.MomentTags
public import Atlas31.Asymmetric.LowAsymmetric
public import Critical31.CentrexFamilies

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The combined list of sporadic examples. The lower bound does not use
the exhaustiveness argument. -/

variable {P Q : Finset ℂ}

/-- No translation is prescribed when testing for a centre of symmetry. -/
def HasCentre (P : Finset ℂ) : Prop := ∃ o : ℂ, ∀ z ∈ P, o+o-z ∈ P

theorem HasCentre.pull (F : PlaneMap) (h : HasCentre (P.image F)) : HasCentre P := by
  obtain ⟨o,ho⟩ := h
  refine ⟨F.symm o,?_⟩
  intro z hz
  have h₁ : F (F.symm o + F.symm o - z) = o+o-F z := by
    generalize he : F.symm o = y
    have he' : F y = o := by rw [←he,F.apply_symm_apply]
    calc
      _ = F y + F y - F z := by
        rw [affine_linear F (y+y-z),map_sub,map_add,affine_linear F y,affine_linear F z]
        abel
      _ = _ := by rw [he']
  have h₂ := ho _ (mem_image_of_mem F hz)
  rw [←h₁] at h₂
  obtain ⟨x,hx,he⟩ := mem_image.mp h₂
  exact F.injective he ▸ hx

theorem doubled_centre (Q : Finset ℂ) : HasCentre (doubled Q) :=
  ⟨0,fun _ hz => by simpa only [add_zero,zero_sub] using neg_doubled hz⟩

theorem FourFamilies.centre (h : FourFamilies P) : HasCentre P := by
  rcases h with (⟨F,A,_,_,he⟩|⟨F,q,m,n,_,_,_,he⟩|⟨F,r,m,n,_,he⟩)|⟨hm,he,F,hF⟩
  · apply HasCentre.pull F;rw [he];exact doubled_centre _
  · apply HasCentre.pull F;rw [he];exact doubled_centre _
  · apply HasCentre.pull F;rw [he];exact doubled_centre _
  apply HasCentre.pull F
  rw [hF]
  refine ⟨0,fun z hz => ?_⟩
  rw [add_zero,zero_sub]
  rcases mem_insert.mp hz with rfl|hz
  · rw [neg_zero];exact mem_insert_self ..
  apply mem_insert_of_mem
  rwa [mem_roots (by omega : 0 < P.card-1),he.neg_pow,
    ←mem_roots (by omega : 0 < P.card-1)]

theorem Atlas.catalogue_centre (h : P ∈ Atlas.catalogue) : HasCentre P := by
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
  exact doubled_centre _

/-- All 117 representatives, in the order 65 + 26 + 7 + 12 + 7. -/
def sporadics : List (Finset ℂ) := Atlas.catalogue ++ asymmetric

theorem sporadics_length : sporadics.length = 117 := by
  rw [sporadics,List.length_append,Atlas.catalogue_length,asymmetric_length]

theorem sporadics_valid (h : P ∈ sporadics) : Critical P ∧ ¬FourFamilies P := by
  rcases List.mem_append.mp h with h|h
  · exact Atlas.catalogue_valid h
  have ha := asymmetric_property h
  exact ⟨ha.1,fun hf => ha.2 hf.centre⟩

theorem sporadics_pairwise :
    sporadics.Pairwise (fun P Q => ∀ F : PlaneMap, P.image F ≠ Q) := by
  refine List.pairwise_append.mpr ⟨Atlas.catalogue_pairwise,asymmetric_pairwise,?_⟩
  intro P hP Q hQ F he
  exact AsymmetricModels.no_center (P:=P) ⟨Q,hQ,F,he⟩ (Atlas.catalogue_centre hP)

theorem sporadics_nodup : sporadics.Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply sporadics_pairwise.imp
  intro P Q h he
  apply h (AffineEquiv.refl ℝ ℂ)
  simpa using he

def Sporadic (P : Finset ℂ) := ∃ Q ∈ sporadics, ∃ F : PlaneMap, P.image F = Q

theorem Sporadic.pull (F : PlaneMap) (h : Sporadic (P.image F)) : Sporadic P := by
  obtain ⟨Q,hQ,G,hG⟩ := h
  exact ⟨Q,hQ,F.trans G,by rw [image_image] at hG;exact hG⟩

theorem Sporadic.valid (h : Sporadic P) : Critical P ∧ ¬FourFamilies P := by
  obtain ⟨Q,hQ,F,hF⟩ := h
  have hc := sporadics_valid hQ
  refine ⟨critical_of_image hF hc.1,fun he => hc.2 ?_⟩
  apply FourFamilies.pull F.symm
  rwa [←hF,image_image,show (F.symm ∘ F) = id from funext F.symm_apply_apply,image_id]

/-- At least 117 pairwise affinely inequivalent examples. -/
theorem sporadics_lower :
    ∃ S : Finset (Finset ℂ), S.card = 117 ∧
      (∀ X ∈ S, Critical X ∧ ¬FourFamilies X) ∧
      (∀ X ∈ S, ∀ Y ∈ S, ∀ F : PlaneMap, X.image F = Y → X = Y) := by
  refine ⟨sporadics.toFinset,(List.toFinset_card_of_nodup sporadics_nodup).trans
    sporadics_length,fun _ h => sporadics_valid (List.mem_toFinset.mp h),?_⟩
  intro X hX Y hY F he
  obtain ⟨i,hi,hx⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hX)
  obtain ⟨j,hj,hy⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hY)
  rcases lt_trichotomy i j with h|h|h
  · exact (List.pairwise_iff_getElem.mp sporadics_pairwise i j hi hj h F (by rwa [hx,hy])).elim
  · subst j;exact hx.symm.trans hy
  apply False.elim
  apply List.pairwise_iff_getElem.mp sporadics_pairwise j i hj hi h F.symm
  rw [hx,hy,←he,image_image,show (F.symm ∘ F) = id from funext F.symm_apply_apply,image_id]

end Directions.Critical
