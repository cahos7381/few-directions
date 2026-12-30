module

public import Addenda.Results.MirrorBudget

/-!
# Half-turns about competing centres
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

variable {P Q S : Finset ℂ} {x y t c : ℂ} {n k m w : ℕ}

theorem chord_product (hx : ‖x‖ = 1) (hy : ‖t-x‖ = 1) : x*(t-x)*conj t = t := by
  have hy' := unit_conj hy
  rw [map_sub] at hy'
  linear_combination x * hy' + (t-x) * unit_conj hx

theorem two_ends (ht : t ≠ 0) (A : Finset ℂ)
    (ha : ∀ x ∈ A, ‖x‖ = 1 ∧ ‖t-x‖ = 1) : A.card ≤ 2 := by
  by_cases hs : A.Nonempty
  · obtain ⟨x,hx⟩ := hs
    have hf : A ⊆ {x,t-x} := by
      intro y hy
      have he := mul_right_cancel₀ (show conj t ≠ 0 by simpa using ht)
        ((chord_product (ha x hx).1 (ha x hx).2).trans
          (chord_product (ha y hy).1 (ha y hy).2).symm)
      have hv : (y-x)*(y-(t-x)) = 0 := by linear_combination he
      simpa only [mem_insert,mem_singleton,mul_eq_zero,sub_eq_zero] using hv
    exact (card_le_card hf).trans card_le_two
  rw [not_nonempty_iff_eq_empty.mp hs]
  simp

theorem other_centre (hc : c ≠ 0) (P Q : Finset ℂ) :
    (P ∩ Q.image (fun y => c+c-y)).card ≤
      2+(P.filter (fun x => ‖x‖ ≠ 1)).card + (Q.filter (fun x => ‖x‖ ≠ 1)).card := by
  let t := c+c
  let A := P.filter (fun x => ‖x‖ = 1 ∧ ‖t-x‖ = 1)
  let X := P.filter (fun x => ‖x‖ ≠ 1)
  let Y := Q.filter (fun x => ‖x‖ ≠ 1)
  have ht : t ≠ 0 := by rw [show t = c+c from rfl,←two_mul];exact mul_ne_zero two_ne_zero hc
  have ha := two_ends ht A (fun x hx => (mem_filter.mp hx).2)
  have hs : P ∩ Q.image (fun y => c+c-y) ⊆ A ∪ X ∪ Y.image (fun y => t-y) := by
    intro x hx
    obtain ⟨hp,hq⟩ := mem_inter.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    by_cases he : ‖t-y‖ = 1
    · by_cases hf : ‖y‖ = 1
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,he,by
          change ‖t-(t-y)‖ = 1
          rwa [sub_sub_cancel]⟩))
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hy,hf⟩))
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,he⟩))
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add_right ha _)) card_image_le))

theorem Example.away (e : Example P Q S n (2*k+1) m) (hc : c ≠ 0) :
    (P ∩ Q.image (fun y => c+c-y)).card ≤ 2*k+3 := by
  have hs : S ⊆ P ∪ Q := fun _ hx => ((e.circle _).mp hx).1
  have he : (P ∪ Q) \ S =
      P.filter (fun x => ‖x‖ ≠ 1) ∪ Q.filter (fun x => ‖x‖ ≠ 1) := by
    ext x
    simp only [mem_sdiff,mem_union,mem_filter,e.circle,ne_eq]
    tauto
  have hd := e.disjoint.mono (filter_subset (fun x => ‖x‖ ≠ 1) P)
    (filter_subset (fun x => ‖x‖ ≠ 1) Q)
  have hf := card_sdiff_add_card_eq_card hs
  rw [he,card_union_of_disjoint hd,card_union_of_disjoint e.disjoint,e.size₁,e.size₂] at hf
  have := e.count
  have := other_centre hc P Q
  omega

theorem Example.best (e : Example P Q S n (2*k+1) m)
    (hw : w < k) (hn : k*(k-w)+2*k+7 ≤ n)
    (hf : n = (P ∩ Trim.negs Q).card + (w+1)) :
    ∀ c : ℂ, (P ∩ Q.image (fun y => c+c-y)).card + (w+1) ≤ n ∧
      ((P ∩ Q.image (fun y => c+c-y)).card + (w+1) = n ↔ c = 0) := by
  intro c
  by_cases hc : c = 0
  · subst c
    simpa only [zero_add,zero_sub,Trim.negs,iff_true,eq_self_iff_true] using
      (show (P ∩ Trim.negs Q).card + (w+1) ≤ n ∧ (P ∩ Trim.negs Q).card + (w+1) = n from
        ⟨hf.ge,hf.symm⟩)
  have := e.away hc
  have h₁ : k ≤ k*(k-w) := by simpa using Nat.mul_le_mul_left k (show 1 ≤ k-w by omega)
  rw [iff_false_intro hc,iff_false]
  omega


open LinearBound Third Trim

variable {A B : Finset ℂ} {D h : ℕ} {v : ℂ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

theorem turn_image (F : PlaneMap) (P Q : Finset ℂ) (c : ℂ) :
    (P.image F ∩ (Q.image F).image (fun y => F c+F c-y)).card =
      (P ∩ Q.image (fun y => c+c-y)).card := by
  rw [←card_image_of_injective (P ∩ _) F.injective,image_inter _ _ F.injective,
    image_image,image_image]
  have he : ((fun y => F c+F c-y) ∘ F) = (F ∘ fun y => c+c-y) := by
    funext y
    simp only [Function.comp_apply]
    rw [affine_linear F c,affine_linear F y,affine_linear F (c+c-y),map_sub,map_add]
    abel
  rw [he]

theorem Near.cost_away (a : Near P Q A B n D C₀) (hc : c ≠ 0) :
    (P ∩ Q.image (fun y => c+c-y)).card ≤
      2+((P ∪ Q) \ (A ∪ B)).card+(P ∩ Q).card := by
  let X := P.filter (fun x => ‖x‖ ≠ 1)
  let Y := Q.filter (fun x => ‖x‖ ≠ 1)
  have hx : X ⊆ P := filter_subset _ _
  have hy : Y ⊆ Q := filter_subset _ _
  have hu : X ∪ Y ⊆ (P ∪ Q) \ (A ∪ B) := by
    intro x he
    rcases mem_union.mp he with he|he
    · exact mem_sdiff.mpr ⟨mem_union_left _ (hx he),fun h =>
        (mem_filter.mp he).2 (a.main.onCurve _ h)⟩
    exact mem_sdiff.mpr ⟨mem_union_right _ (hy he),fun h =>
        (mem_filter.mp he).2 (a.main.onCurve _ h)⟩
  have := card_le_card hu
  have := card_le_card (inter_subset_inter hx hy)
  have := card_union_add_card_inter X Y
  have : (P ∩ Q.image (fun y => c+c-y)).card ≤ 2+X.card+Y.card := other_centre hc P Q
  have := a.two
  omega


theorem Near.other (a : Near P Q A B n D C₀)
    (hi : (P ∩ Q).card ≤ 1) (hc : c ≠ 0) :
    (P ∩ Q.image (fun y => c+c-y)).card ≤ 2*D+2 := by
  have := a.cost_away hc
  have := a.main.bound
  have := card_sdiff_add_card_eq_card a.main.sub
  have := a.two
  omega

theorem Near.skew_turns (a : Near P Q A B n D C₀) (l : Layers A B h 1 v)
    (he : (1:ℂ)^h ≠ (-v)^h) :
    Disjoint P Q ∧ Disjoint P (negs Q) ∧
      ∀ c : ℂ, (P ∩ Q.image (fun y => c+c-y)).card ≤ 2*D := by
  obtain ⟨_,hz,hd,_⟩ := a.separate l he
  have hu : Disjoint P (negs Q) := by
    refine disjoint_left.mpr ?_
    intro x hp hq
    rw [mem_negs] at hq
    by_cases ha : ‖x‖ = 1
    · have hx : x ∈ A := a.rim ▸ mem_filter.mpr ⟨hp,ha⟩
      have hy : -x ∈ B := a.swap.rim ▸ mem_filter.mpr ⟨hq,by rwa [norm_neg]⟩
      have ht := neg_eq (l.swap.pow hy)
      rw [neg_neg] at ht
      exact he ((l.pow hx).symm.trans ht)
    exact he (a.opposed l hp hq (fun e => hz (mem_union_left _ (e ▸ hp))) ha)
  refine ⟨hd,hu,fun c => ?_⟩
  by_cases hc : c = 0
  · subst c
    simp only [zero_add,zero_sub]
    change (P ∩ negs Q).card ≤ _
    rw [disjoint_iff_inter_eq_empty.mp hu,card_empty]
    exact Nat.zero_le _
  have hb : (P ∪ Q).card ≤ (A ∪ B).card+2*(D-1) := by
    by_contra! ht
    exact hz (mem_sdiff.mp (a.main.full ht).1).1
  have := a.cost_away hc
  rw [disjoint_iff_inter_eq_empty.mp hd,card_empty] at this
  have := card_sdiff_add_card_eq_card a.main.sub
  have := a.two
  omega

theorem Near.pull_away (F : PlaneMap) (a : Near (P.image F) (Q.image F) A B n D C₀)
    (hi : (P ∩ Q).card ≤ 1) :
    ∀ c : ℂ, c ≠ F.symm 0 → (P ∩ Q.image (fun y => c+c-y)).card ≤ 2*D+2 := by
  intro c hc
  rw [← turn_image F]
  exact a.other (by rwa [←image_inter _ _ F.injective,card_image_of_injective _ F.injective])
    (fun h => hc ((F.symm_apply_apply c).symm.trans (congrArg F.symm h)))

end Duo

end Directions
