/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.TwoLines.TwoQuotaForm
public import Odd31.TwoLines.TwoLayer

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace TwoLine

variable {X Y Z L M : Finset ℂ} {p q u v w : ℂ} {A B D E H R' : Finset ℝ} {r s i j k m n : ℕ} {t a' b' c d e : ℝ}

def post (B : Finset ℝ) := B.image (fun y => (⟨0,y⟩:ℂ))

theorem mem_post : p∈post B ↔ p.im∈B ∧ p.re=0 := by
  constructor
  · intro hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact ⟨ha,rfl⟩
  rintro ⟨ha,he⟩
  exact mem_image.mpr ⟨_,ha,Complex.ext he.symm rfl⟩

theorem pv (ha : t∈B) : (⟨0,t⟩:ℂ)∈post B := mem_post.mpr ⟨ha,rfl⟩

@[simp] theorem card_post (B : Finset ℝ) : (post B).card=B.card :=
  card_image_of_injective _ (fun _ _ h => congrArg Complex.im h)

def axes (A B : Finset ℝ) (Z : Finset ℂ) := layer 0 A ∪ post B ∪ Z

theorem sub_h : layer 0 A⊆axes A B Z := (subset_union_left ..).trans (subset_union_left ..)
theorem sub_v : post B⊆axes A B Z := (subset_union_right ..).trans (subset_union_left ..)
theorem sub_z : Z⊆axes A B Z := subset_union_right ..

theorem cases_axes (hz : Z⊆{(0:ℂ)}) (hp : p∈axes A B Z) :
    (p.re∈A ∧ p.im=0) ∨ (p.im∈B ∧ p.re=0) ∨ p=0 := by
  rcases mem_union.mp hp with hp|hp
  · exact (mem_union.mp hp).imp (fun h => mem_layer.mp h) (fun h => Or.inl (mem_post.mp h))
  exact Or.inr (Or.inr (mem_singleton.mp (hz hp)))

theorem vertical_or_horizontal (hz : Z⊆{(0:ℂ)}) (hp : p∈axes A B Z) :
    p.re=0 ∨ p.im=0 := by
  rcases cases_axes hz hp with ⟨_,h⟩|⟨_,h⟩|rfl
  · exact Or.inr h
  · exact Or.inl h
  exact Or.inl rfl

namespace Proper

theorem card_axes (h : Proper A B) (hz : Z⊆{(0:ℂ)}) :
    (axes A B Z).card=A.card+B.card+Z.card := by
  have h₁ : Disjoint (layer 0 A) (post B) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact h.nz.ne (mem_layer.mp hp).1 (mem_post.mp hq).2
  have h₂ : Disjoint (layer 0 A ∪ post B) Z := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain rfl := mem_singleton.mp (hz hq)
    rcases mem_union.mp hp with hp|hp
    · exact h.nz (mem_layer.mp hp).1
    exact h.nz' (mem_post.mp hp).1
  rw [axes,card_union_of_disjoint h₂,card_union_of_disjoint h₁,card_layer,card_post]

theorem angles_axes (h : Proper A B) (hz : Z⊆{(0:ℂ)}) :
    angles (axes A B Z) = insert 0 ((ratios A B).image Neg.neg) := by
  ext t
  constructor
  · intro ht
    obtain ⟨p,hp,q,hq,hn,rfl⟩ := mem_angles.mp ht
    rcases cases_axes hz hp with ⟨hp,h₁⟩|⟨hp,h₁⟩|rfl <;>
      rcases cases_axes hz hq with ⟨hq,h₂⟩|⟨hq,h₂⟩|rfl
    · exact (hn (h₁.trans h₂.symm)).elim
    · rw [angle_swap]
      exact mem_insert_of_mem (mem_image.mpr ⟨_,h.signed.hit _ hp _ hq,
        by simp [angle,h₁,h₂,neg_div]⟩)
    · exact (hn h₁).elim
    · exact mem_insert_of_mem (mem_image.mpr ⟨_,h.signed.hit _ hq _ hp,
        by simp [angle,h₁,h₂,neg_div]⟩)
    · simp [angle,h₁,h₂]
    · simp [angle,h₁]
    · exact (hn h₂.symm).elim
    · simp [angle,h₂]
    exact (hn rfl).elim
  intro ht
  rcases mem_insert.mp ht with rfl|ht
  · obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h.den
    exact mem_angles.mpr ⟨_,sub_v (pv hx),_,sub_v (pv hy),hxy,by simp [angle]⟩
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_ratios.mp hu
  exact mem_angles.mpr ⟨_,sub_v (pv hy),_,sub_h (point 0 hx),h.nz'.ne hy,
    by simp [angle,neg_div]⟩

theorem directions (h : Proper A B) (hz : Z⊆{(0:ℂ)}) :
    (lines (axes A B Z)).card=(ratios A B).card+2 := by
  have hn : (0:ℝ)∉(ratios A B).image Neg.neg := by
    simpa using (show (0:ℝ)∉ratios A B from h.ratios_nz)
  have hh : code 1 ∈ codes (axes A B Z) := horizontal sub_h h.num
  rw [←angles_exact hh,h.angles_axes hz,card_insert_of_notMem hn,
    card_image_of_injective _ neg_injective]

theorem axes_iff (h : Proper A B) (hz : Z⊆{(0:ℂ)}) :
    EvenCritical (axes A B Z) ↔ Even (A.card+B.card+Z.card) ∧ axialForm A B Z.card := by
  have hc : Z.card≤1 := (card_le_card hz).trans_eq (card_singleton _)
  constructor
  · intro hp
    have he := hp.even
    rw [h.card_axes hz] at he
    refine ⟨he,(h.classify hc he).mp ?_⟩
    have ht := hp.count
    rwa [h.directions hz,h.card_axes hz] at ht
  rintro ⟨he,hf⟩
  obtain ⟨t,ht⟩ := h.nonempty'
  exact ⟨noncollinear sub_h h.num (sub_v (pv ht)) (h.nz'.ne ht),by rwa [h.card_axes hz],
    by rw [h.directions hz,h.card_axes hz];exact (h.classify hc he).mpr hf⟩

end Proper

end TwoLine


end Directions.Critical
