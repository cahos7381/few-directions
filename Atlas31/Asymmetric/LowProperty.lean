/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.LowOuter
public import Critical31.Geometry.CriticalModelCount

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ShortAsym

open Complex

theorem triangle_sum {t : ℝ} (ht : 1<t) :
    ∑ z ∈ triangle t, z = (1-t) • ((t-2) • I) := by
  rw [triangle,(tri_good ht).total (zero_lt_one.trans ht)]
  congr 1
  rw [tri,sum_insert,sum_insert,sum_singleton]
  · rw [sub_smul,one_smul,sub_smul,two_smul]
    abel
  · simp [Complex.ext_iff]
  simp [Complex.ext_iff]
  intro hh
  linarith

theorem triangles_inequivalent (F : PlaneMap) : (triangle 2).image F ≠ triangle g := by
  intro he
  have h₀ : F 0 = 0 := by
    have hb : Balanced (triangle 2) 0 := (tri_good (by norm_num)).balanced (by norm_num)
    have hb' : Balanced (triangle g) 0 := (tri_good g_pos).balanced (zero_lt_one.trans g_pos)
    exact (he ▸ hb.image F : Balanced (triangle g) (F 0)).unique hb'
  have hs : ∑ x ∈ triangle 2, x = 0 := by rw [triangle_sum (by norm_num),sub_self,zero_smul,smul_zero]
  have hn : ∑ y ∈ triangle g, y ≠ 0 := by
    rw [triangle_sum g_pos]
    exact smul_ne_zero (sub_ne_zero.mpr g_pos.ne)
      (smul_ne_zero (sub_ne_zero.mpr golden.2.1.ne) I_ne_zero)
  apply hn
  rw [←he,sum_image F.injective.injOn]
  have hf (x : ℂ) : F x = F.linear x := by rw [affine_linear F x,h₀,add_zero]
  rw [sum_congr rfl (fun x _ => hf x),←map_sum,hs,map_zero]

theorem size_inequivalent {P Q : Finset ℂ} (h : P.card ≠ Q.card) (F : PlaneMap) :
    P.image F ≠ Q := by
  intro he
  exact h (by rw [←he,card_image_of_injective _ F.injective])

end ShortAsym

open ShortAsym

theorem asymmetric_property {Q : Finset ℂ} (hq : Q ∈ asymmetric) :
    Critical Q ∧ ¬∃ o : ℂ, ∀ z ∈ Q, o+o-z ∈ Q := by
  simp only [asymmetric,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨fano_critical,(tri_good (by norm_num)).no_center (by norm_num)
      ⟨1,by simp [tri]⟩⟩
  · exact ⟨kite_critical,(tri_good g_pos).no_center g_pos ⟨1,by simp [tri]⟩⟩
  · exact ⟨spike_critical,(thorn_good r_pos).no_center r_pos ⟨1,by simp [thorn]⟩⟩
  · exact ⟨pent_critical,(pent_good g_pos).no_center (by linarith [g_pos]) ⟨1,by simp [pent]⟩⟩
  · exact ⟨golden.2.2.critical,golden.2.2.no_center⟩
  · exact ⟨cubic.2.2.critical,cubic.2.2.no_center⟩
  exact ⟨last.2.2.critical,last.2.2.no_center⟩

theorem AsymmetricModels.critical {P : Finset ℂ} (hm : AsymmetricModels P) : Critical P := by
  obtain ⟨_,hQ,_,he⟩ := hm
  exact critical_of_image he (asymmetric_property hQ).1

theorem AsymmetricModels.no_center {P : Finset ℂ} (hm : AsymmetricModels P) :
    ¬∃ o : ℂ, ∀ z ∈ P, o+o-z ∈ P := by
  obtain ⟨Q,hQ,F,he⟩ := hm
  rintro ⟨o,ho⟩
  apply (asymmetric_property hQ).2
  refine ⟨F o,?_⟩
  rw [←he]
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have hh : F (o+o-x) = F o+F o-F x := by
    rw [affine_linear F (o+o-x),map_sub,map_add,affine_linear F o,affine_linear F x]
    abel
  rw [←hh]
  exact mem_image_of_mem F (ho x hx)

theorem asymmetric_pairwise :
    asymmetric.Pairwise (fun P Q => ∀ F : PlaneMap, P.image F ≠ Q) := by
  simp only [asymmetric,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,IsEmpty.forall_iff]
  have h₁ := golden.2.2.inequivalent cubic.2.2 (by linarith [golden.1,cubic.2.1])
  have h₂ := golden.2.2.inequivalent last.2.2 (by linarith [golden.1,last.2.1])
  have h₃ := cubic.2.2.inequivalent last.2.2 (by linarith [cubic.1,last.2.1])
  repeat' constructor
  all_goals
    first | exact fun _ => trivial | exact triangles_inequivalent | exact h₁ | exact h₂ | exact h₃ |
      (apply size_inequivalent
       norm_num [triangle_card (by norm_num : (1:ℝ)<2),triangle_card g_pos,spike_card r_pos,
         pentagram_card g_pos,golden.2.2.card,cubic.2.2.card,last.2.2.card])

end Directions.Critical
