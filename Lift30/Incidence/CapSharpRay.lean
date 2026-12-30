/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpRigid

/-!
# Adding a pair at a cost of exactly one direction below the upper count

Choose an old direction whose line through zero contains no old point.
Along this line each coincidence between a new fan and an old direction
excludes at most one scalar. The direction of the pair itself stays old.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound Trim
variable {P A : Finset ℂ} {x p v d : ℂ} {r : ℝ} {h : ℕ}

theorem ray_injective (hv : v ≠ 0) (hx : x ≠ 0) (hd : code x ≠ code v) :
    Function.Injective (fun t : ℝ => fan x (t • v)) := by
  have hh (t : ℝ) : x ≠ t • v := fun he => hd ((code_eq_iff hx hv).mpr ⟨t,he.symm⟩)
  intro t s he
  by_contra hn
  have hts : t • v ≠ s • v := fun e =>
    (smul_ne_zero (sub_ne_zero.mpr hn) hv) (by rw [sub_smul,e,sub_self])
  have hc := fan_chord (hh t) (hh s) hts he
  rw [← sub_smul,code_smul _ (sub_ne_zero.mpr (Ne.symm hn))] at hc
  obtain ⟨q,hq⟩ := (code_eq_iff (sub_ne_zero.mpr (hh t).symm) hv).mp hc
  exact hd ((code_eq_iff hx hv).mpr ⟨t-q,by rw [sub_smul,hq,sub_sub_cancel]⟩)

theorem ray_fresh (hz : 0 ∉ P) (hr : 0 < r) (hc : d ∈ codes P) (hd : d ∉ P.image code) :
    ∃ p, p ≠ 0 ∧ ‖p‖ < r ∧ code p = d ∧ Fresh P p := by
  obtain ⟨a,_,b,_,hab,rfl⟩ := mem_codes.mp hc
  let v := a-b
  have hv : v ≠ 0 := sub_ne_zero.mpr hab
  let T (x c : ℂ) := {t : ℝ | fan x (t • v) = c}
  have hf : (⋃ x ∈ (P : Set ℂ), ⋃ c ∈ (codes P : Set ℂ), T x c).Finite := by
    refine P.finite_toSet.biUnion ?_
    intro x hx
    have hu := ray_injective hv (show x ≠ 0 from fun e => hz (e ▸ hx))
      (fun he => hd (mem_image.mpr ⟨x,hx,he⟩))
    refine (codes P).finite_toSet.biUnion (fun c _ => Set.Subsingleton.finite ?_)
    intro t ht s hs
    exact hu (Eq.trans (show fan x (t • v) = c from ht) (Eq.symm hs))
  have hv' := norm_pos_iff.mpr hv
  obtain ⟨t,⟨ht,ht'⟩,hn⟩ := (Set.Ioo_infinite (div_pos hr hv')).exists_notMem_finset hf.toFinset
  have he : code (t • v) = code (a-b) := code_smul v ht.ne'
  refine ⟨t • v,smul_ne_zero ht.ne' hv,?_,he,fun hh => hd (mem_image.mpr ⟨_,hh,he⟩),?_⟩
  · rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact (lt_div_iff₀ hv').mp ht'
  intro x hx hbad
  apply hn
  exact hf.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨x,hx,Set.mem_iUnion₂.mpr
    ⟨fan (t • v) x,hbad,code_sub_swap ..⟩⟩)

theorem radial_pair (hg : General P) (hs : SymmetricAtZero P)
    (hp : p ≠ 0) (hc : code p ∈ codes P) (hf : Fresh P p) :
    General (insert (-p) (insert p P)) ∧
      (lines (insert (-p) (insert p P))).card = (lines P).card + P.card := by
  have ha : fan p 0 ∈ codes P := by rwa [fan,zero_sub,code_neg]
  constructor
  · have hd (x) (hx : x ∈ P) : fan (-p) p ≠ fan (-p) x := by
      rw [opposite_axis hp,←Filling.neg_fan]
      exact fun he => hf.2 _ (hs _ hx) (he ▸ ha)
    apply Twin.general_add (Twin.general_add hg hf.inj)
    intro x hx y hy he
    rcases mem_insert.mp hx with rfl|hx
    · exact ((mem_insert.mp hy).resolve_right (fun hy => hd _ hy he)).symm
    rcases mem_insert.mp hy with h|hy
    · rw [h] at he
      exact (hd _ hx he.symm).elim
    rw [←Filling.neg_fan,←Filling.neg_fan] at he
    exact neg_injective (hf.inj (hs _ hx) (hs _ hy) he)
  have hu : codes (insert (-p) (insert p P)) = codes (insert p P) := by
    rw [add_codes hs hp hf.1,codes_insert hf.1,image_insert,union_insert,
      insert_eq_of_mem (mem_union_left _ ha)]
  rw [card_lines,hu,←card_lines,hf.count]

theorem old_ray (hh : 0 < h) (ha : OneLayer A h) (hl : A.card < h) :
    ∃ d ∈ codes (both A), d ∉ (both A).image code := by
  have he : (both A).image code ⊆ A.image code := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    rcases mem_both.mp hx with hx|hx
    · exact mem_image_of_mem _ hx
    exact mem_image.mpr ⟨-x,hx,code_neg _⟩
  have ht := (card_le_card he).trans card_image_le
  have hv := card_le_card (codes_mono (show A ⊆ both A from subset_union_left))
  rw [ha.card hh] at hv
  exact exists_mem_notMem_of_card_lt_card (by omega)

end Directions.BandGap.Lift.CapSharp
