/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.LowModels
public import Critical31.Spokes.CentrexSymmetry

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ShortAsym

open Complex

variable {S : Finset ℂ} {t : ℝ} {x y v : ℂ}

def NoOpp (S : Finset ℂ) : Prop := ∀ x ∈ S, ∀ a : ℝ, a < 0 → a • x ∉ S

theorem NoOpp.zero (h : NoOpp S) : 0 ∉ S := by
  intro hz
  apply h _ hz (-1) (by norm_num)
  rwa [smul_zero]

theorem NoOpp.disjoint (h : NoOpp S) (ht : 0 < t) :
    Disjoint S (S.image fun z => (-t) • z) := by
  apply disjoint_left.mpr
  intro z hz hh
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
  exact h y hy _ (neg_neg_of_pos ht) hz

theorem NoOpp.out (h : NoOpp S) (ht : 0 < t) : 0 ∉ S ∪ (S.image fun z => (-t) • z) := by
  intro h₀
  rcases mem_union.mp h₀ with he|he
  · exact h.zero he
  obtain ⟨y,hy,he⟩ := mem_image.mp he
  exact smul_ne_zero (neg_ne_zero.mpr ht.ne') (show y ≠ 0 from fun e => h.zero (e ▸ hy)) he

theorem mem_arms : x ∈ arms t S ↔ x = 0 ∨ x ∈ S ∨ ∃ y ∈ S, x = (-t) • y := by
  simp [arms,eq_comm]

theorem NoOpp.card (h : NoOpp S) (ht : 0 < t) : (arms t S).card = 2*S.card+1 := by
  have hi : Function.Injective (fun z : ℂ => (-t) • z) :=
    smul_right_injective ℂ (neg_ne_zero.mpr ht.ne')
  rw [arms,card_insert_of_notMem (h.out ht),card_union_of_disjoint (h.disjoint ht),
    card_image_of_injective _ hi,two_mul]

theorem NoOpp.total (h : NoOpp S) (ht : 0 < t) :
    ∑ z ∈ arms t S, z = (1-t) • ∑ z ∈ S, z := by
  have hi : Function.Injective (fun z : ℂ => (-t) • z) :=
    smul_right_injective ℂ (neg_ne_zero.mpr ht.ne')
  rw [arms,sum_insert (h.out ht),sum_union (h.disjoint ht),sum_image hi.injOn,
    zero_add,←Finset.smul_sum,neg_smul,sub_smul,one_smul,sub_eq_add_neg]

theorem ray_neg (ht : 0 < t) :
    (-t) • x ∈ rayPts (arms t S) 0 v ↔
      (-t) • x ∈ arms t S ∧ ∃ a : ℝ, 0 < a ∧ x = a • (-v) := by
  rw [mem_rayPts]
  simp only [zero_add]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,ha,he⟩
    refine ⟨a/t,div_pos ha ht,?_⟩
    apply smul_right_injective ℂ (neg_ne_zero.mpr ht.ne')
    dsimp only
    rw [he,smul_smul,neg_mul,mul_div_cancel₀ _ ht.ne',neg_smul,smul_neg,neg_neg]
  rintro ⟨a,ha,rfl⟩
  exact ⟨t*a,mul_pos ht ha,by rw [smul_smul,neg_mul,neg_smul,smul_neg,neg_neg]⟩

theorem NoOpp.ray_card (h : NoOpp S) (ht : 0 < t) (hv : v ≠ 0) :
    (rayPts (arms t S) 0 v).card = (rayPts S 0 v).card + (rayPts S 0 (-v)).card := by
  have hi : Function.Injective (fun z : ℂ => (-t) • z) :=
    smul_right_injective ℂ (neg_ne_zero.mpr ht.ne')
  have hu : rayPts (arms t S) 0 v =
      rayPts S 0 v ∪ (rayPts S 0 (-v)).image (fun z => (-t) • z) := by
    ext x
    rw [mem_union,mem_image]
    constructor
    · intro hx
      obtain ⟨hx',a,ha,he⟩ := mem_rayPts.mp hx
      rcases mem_arms.mp hx' with hz|hs|⟨y,hy,rfl⟩
      · rw [hz,zero_add] at he
        exact (smul_ne_zero ha.ne' hv he.symm).elim
      · exact Or.inl (mem_rayPts.mpr ⟨hs,a,ha,he⟩)
      obtain ⟨_,b,hb,hb'⟩ := (ray_neg ht).mp hx
      exact Or.inr ⟨y,mem_rayPts.mpr ⟨hy,b,hb,by rwa [zero_add]⟩,rfl⟩
    rintro (hh|⟨y,hy,rfl⟩)
    · obtain ⟨hx,hh⟩ := mem_rayPts.mp hh
      exact mem_rayPts.mpr ⟨mem_arms.mpr (Or.inr (Or.inl hx)),hh⟩
    obtain ⟨hy,b,hb,he⟩ := mem_rayPts.mp hy
    exact (ray_neg ht).mpr ⟨mem_arms.mpr (Or.inr (Or.inr ⟨y,hy,rfl⟩)),b,hb,by simpa using he⟩
  have hd : Disjoint (rayPts S 0 v) ((rayPts S 0 (-v)).image (fun z => (-t) • z)) :=
    (h.disjoint ht).mono (filter_subset ..) (image_mono _ (filter_subset ..))
  rw [hu,card_union_of_disjoint hd,card_image_of_injective _ hi]

theorem NoOpp.balanced (h : NoOpp S) (ht : 0 < t) : Balanced (arms t S) 0 := by
  refine ⟨mem_insert_self ..,fun v hv => ?_⟩
  rw [h.ray_card ht hv,h.ray_card ht (neg_ne_zero.mpr hv),neg_neg,add_comm]

theorem NoOpp.no_center (h : NoOpp S) (ht : 1 < t) (hne : S.Nonempty) :
    ¬∃ o : ℂ, ∀ z ∈ arms t S, o+o-z ∈ arms t S := by
  rintro ⟨o,ho⟩
  let F : PlaneMap := AffineEquiv.pointReflection ℝ o
  have hf (z : ℂ) : F z = o+o-z := by change o-z+o = _; abel
  have hu : (arms t S).image F = arms t S := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      rw [hf]
      exact ho _ hy
    rw [card_image_of_injective _ F.injective]
  have ht' := zero_lt_one.trans ht
  have hb := h.balanced ht'
  have hb' := hb.image F
  rw [hu,hf,sub_zero] at hb'
  have h₀ := hb'.unique hb
  obtain ⟨x,hx,hm⟩ := S.exists_max_image (fun x => ‖x‖) hne
  have hn : x ≠ 0 := by rintro rfl; exact h.zero hx
  have hmem := ho _ (mem_arms.mpr (Or.inr (Or.inr ⟨x,hx,rfl⟩)))
  rw [h₀,zero_sub,neg_smul,neg_neg] at hmem
  rcases mem_arms.mp hmem with he|he|⟨y,hy,he⟩
  · exact smul_ne_zero ht'.ne' hn he
  · have hl := hm _ he
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht'] at hl
    exact (lt_mul_of_one_lt_left (norm_pos_iff.mpr hn) ht).not_ge hl
  have he' : x = (-1:ℝ) • y := smul_right_injective ℂ ht'.ne'
    (by dsimp only; rw [he,smul_smul,mul_neg_one])
  exact h _ hy _ (by norm_num : (-1:ℝ)<0) (he' ▸ hx)

end ShortAsym

end Directions.Critical
