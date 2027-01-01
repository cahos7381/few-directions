/-
Few Directions Project. Apache-2.0.
-/
module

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

def apex (A : Finset ℝ) := insert I (layer 0 A)

@[simp] theorem card_apex (A : Finset ℝ) : (apex A).card=A.card+1 := by
  rw [apex,card_insert_of_notMem (by simp [mem_layer]),card_layer]

theorem apex_angles (A : Finset ℝ) : angles (apex A) = A.image Neg.neg := by
  ext t
  constructor
  · intro ht
    obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_angles.mp ht
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
    · exact (hn rfl).elim
    · obtain ⟨hy,he⟩ := mem_layer.mp hy
      exact mem_image.mpr ⟨_,hy,by simp [angle,he]⟩
    · obtain ⟨hx,he⟩ := mem_layer.mp hx
      exact mem_image.mpr ⟨_,hx,by simp [angle,he,div_neg]⟩
    exact (hn ((mem_layer.mp hx).2.trans (mem_layer.mp hy).2.symm)).elim
  intro ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  exact mem_angles.mpr ⟨I,mem_insert_self _ _,_,mem_insert_of_mem (point _ hx),
    one_ne_zero,by simp [angle]⟩

theorem apex_even (ha : 2≤A.card) (hn : Odd A.card) : EvenCritical (apex A) := by
  refine ⟨noncollinear (subset_insert _ _) ha (mem_insert_self _ _) one_ne_zero,?_,?_⟩
  · obtain ⟨m,hm⟩ := hn
    exact ⟨m+1,by rw [card_apex];omega⟩
  have hh : code 1 ∈ codes (apex A) := horizontal (subset_insert _ _) ha
  rw [←angles_exact hh,apex_angles,
    card_image_of_injective _ neg_injective,card_apex]

theorem apex_symmetric (ha : 2≤A.card) (h : Completion (apex A) a) :
    a.im= -1 ∧ ∀ t∈A, a.re-t∈A := by
  have hn : a.im≠0 := by
    intro he
    have hh := join h (mem_insert_self _ _) (by simp [he])
    rw [apex_angles] at hh
    obtain ⟨u,hu,he'⟩ := mem_image.mp hh
    simp [angle,he] at he'
    exact h.1 (mem_insert_of_mem (mem_layer.mpr ⟨he' ▸ hu,he⟩))
  let f := fun t : ℝ => (t-a.re)/a.im
  have hf (t : ℝ) (ht : t∈A) : f t∈A := by
    have hh := join h (mem_insert_of_mem (point 0 ht)) (Ne.symm hn)
    rw [apex_angles] at hh
    obtain ⟨u,hu,he⟩ := mem_image.mp hh
    simp [angle,div_neg] at he
    simpa only [he] using hu
  have hf' : StrictMono (f ∘ f) := by
    intro x y hxy
    have hform (t : ℝ) : f (f t)=(t-a.re-a.re*a.im)/a.im^2 := by
      unfold f
      field_simp
    rw [Function.comp_apply,Function.comp_apply,hform,hform,div_lt_div_iff_of_pos_right
      (sq_pos_of_ne_zero hn)]
    linarith
  have hs (t : ℝ) (ht : t∈A) : t-a.re-a.re*a.im = t*a.im^2 := by
    have hh := fixed hf' (fun x hx => hf _ (hf _ hx)) ht
    simp only [Function.comp_apply,f] at hh
    field_simp at hh
    linarith
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp ha
  have he : (x-y)*(a.im-1)*(a.im+1)=0 := by
    linear_combination hs y hy - hs x hx
  have h₂ : a.im≠1 := by
    intro he'
    have hh := hs x hx
    rw [he'] at hh
    exact h.1 (mem_insert.mpr (Or.inl (Complex.ext (by rw [I_re];linarith) he')))
  have he' : a.im= -1 := eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr h₂)))
  refine ⟨he',fun t ht => ?_⟩
  simpa [f,he',div_neg] using hf t ht

theorem apex_completion_iff (ha : 2≤A.card) (hn : Odd A.card) :
    (∃ a, Completion (apex A) a) ↔ ∃ c : ℝ, ∀ t∈A, c-t∈A := by
  refine ⟨fun ⟨a,h⟩ => ⟨a.re,(apex_symmetric ha h).2⟩,?_⟩
  rintro ⟨c,hc⟩
  have hs : SymmetricAt ((apex A).erase I) (↑(c/2):ℂ) := by
    rw [apex,erase_insert (by simp [mem_layer])]
    intro p hp
    obtain ⟨hp,he⟩ := mem_layer.mp hp
    apply mem_layer.mpr
    simpa [he,show c/2+c/2=c by ring] using hc _ hp
  exact ⟨_,(core_completion (apex_even ha hn) (mem_insert_self _ _) hs).1⟩


end TwoLine


end Directions.Critical
