/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Overlaps.CGTailReps

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Tail

/-! Jointly controlling the outside of translation and dilation.
A selected long-fibre endpoint in the dilate need only be discarded when
all the original sites of that fibre have been taken. -/

open Fibres

variable {A R B T G U V : Finset ℂ} {q x y : ℂ} {M e i j : ℕ} {f : ℂ → ℂ}

theorem relocate (hr : Reps A R) (hg : G ⊆ R)
    (hf : ∀ x∈G, ¬cell A horizontal x ⊆ B) :
    ∃ f : ℂ → ℂ, let V := B.filter fun x => x∈A ∨ x∈G
      Set.InjOn f ↑V ∧ ∀ x∈V, f x∈A ∧ f x-x∈horizontal := by
  have hh (x : ℂ) (hx : x∈G) : ∃ y∈cell A horizontal x, y∉B :=
    not_subset.mp (hf x hx)
  choose! g h₁ h₂ using hh
  let f (x : ℂ) := if x∈A then x else g x
  have he {x : ℂ} (hx : x∈G) : f x=g x := ite_eq_right (hr.end_free (hg hx))
  have ha {x : ℂ} (hx : x∈A) : f x=x := ite_eq_left hx
  refine ⟨f,?_,?_⟩
  · intro x hx y hy heq
    obtain ⟨hx,hx'|hx'⟩ := mem_filter.mp hx
    · rw [ha hx'] at heq
      rcases (mem_filter.mp hy).2 with hy'|hy'
      · rwa [ha hy'] at heq
      rw [he hy'] at heq
      exact False.elim (h₂ _ hy' (heq ▸ hx))
    rw [he hx'] at heq
    obtain ⟨hy,hy'|hy'⟩ := mem_filter.mp hy
    · rw [ha hy'] at heq
      exact False.elim (h₂ _ hx' (heq.symm ▸ hy))
    rw [he hy'] at heq
    apply hr.unique (hg hx') (hg hy')
    have h := (member.mp (h₁ _ hx')).2
    rw [heq] at h
    simpa using horizontal.sub_mem (member.mp (h₁ _ hy')).2 h
  intro x hx
  rcases (mem_filter.mp hx).2 with hx|hx
  · rw [ha hx]
    simp [hx]
  rw [he hx]
  exact member.mp (h₁ _ hx)

theorem rematch (hr : Reps A R) (he : (joint A q).card ≤ e)
    (hb : B ⊆ A.image (q*·)) (M : ℕ) :
    ∃ (V : Finset ℂ) (f : ℂ → ℂ) (c : ℕ),
      V ⊆ B ∧ Set.InjOn f ↑V ∧ (∀ x∈V, f x∈A ∧ f x-x∈horizontal) ∧
      M*c ≤ B.card ∧ B.card ≤ V.card+e ∧ B.card+(long A R M).card ≤ V.card+e+c := by
  let T := long A R M
  let F := T.filter fun x => cell A horizontal x ⊆ B
  let G := T \ F
  let V := B.filter fun x => x∈A ∨ x∈G
  have hT : T ⊆ R := long_sub ..
  have hG : G ⊆ R := sdiff_subset.trans hT
  have hf : ∀ x∈G, ¬cell A horizontal x ⊆ B := by
    intro x hx hh
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hh⟩)
  obtain ⟨f,hfi,hfm⟩ := relocate hr hG hf
  have hc : M*F.card ≤ B.card :=
    hr.capacity (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)
  have hu : V ⊆ B := filter_subset _ _
  have hd : B \ V ⊆ joint A q := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨hb hx,fun h => hx' (mem_filter.mpr ⟨hx,.inl h⟩)⟩)
  have hv : B \ V ⊆ (joint A q \ T) ∪ F := by
    intro x hx
    by_cases h : x∈T
    · apply mem_union_right
      by_contra hh
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,
        .inr (mem_sdiff.mpr ⟨h,hh⟩)⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hd hx,h⟩)
  have hs := card_sdiff_add_card_eq_card hu
  have hs' := card_sdiff_add_card_eq_card (show T ⊆ joint A q from hr.long_sub_joint)
  have hi := card_le_card hd
  have hi' := (card_le_card hv).trans (card_union_le ..)
  exact ⟨V,f,F.card,hu,hfi,hfm,hc,by omega,by change B.card+T.card ≤ _;omega⟩

open Polynomial

theorem horizontal_flag (q : ℂ) (i : ℕ) : horizontal ≤ flag q (i+1) := by
  apply AddSubgroup.zmultiples_le.mpr
  exact ⟨1,fun j hj => by simp [coeff_one,show j≠0 by omega],by simp⟩

theorem flag_shift (h : x∈flag q i) : q*x∈flag q (i+1) := by
  obtain ⟨p,hp,rfl⟩ := h
  refine ⟨X*p,?_,by rw [_root_.map_mul,aeval_X]⟩
  rintro (_|j) hj
  · omega
  rw [coeff_X_mul]
  exact hp _ (by omega)

theorem flag_power (h : x∈flag q i) (j : ℕ) : q^j*x∈flag q (j+i) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ',mul_assoc,show j+1+i=j+i+1 by omega]
    exact flag_shift ih

structure Track (A B : Finset ℂ) (q : ℂ) (i : ℕ) (U : Finset ℂ) (f : ℂ → ℂ) : Prop where
  source : U ⊆ A
  injective : Set.InjOn f ↑U
  into : ∀ x∈U, f x∈B
  offset : ∀ x∈U, f x-q^i*x∈flag q i

theorem initial (A : Finset ℂ) (q : ℂ) : Track A A q 0 A id :=
  ⟨Subset.refl _,Function.injective_id.injOn,fun _ hx => hx,by simp⟩

theorem Track.advance (h : Track A A q i U f) (hq : q≠0) (hr : Reps A R)
    (he : (joint A q).card ≤ e) (M : ℕ) :
    ∃ (V : Finset ℂ) (g : ℂ → ℂ) (c : ℕ),
      Track A A q (i+1) V g ∧ M*c ≤ U.card ∧ U.card ≤ V.card+e ∧
        U.card+(long A R M).card ≤ V.card+e+c := by
  let b (x : ℂ) := q*f x
  have hi : Set.InjOn b ↑U := by
    intro x hx y hy hxy
    exact h.injective hx hy (mul_left_cancel₀ hq hxy)
  have hb : U.image b ⊆ A.image (q*·) :=
    image_subset_iff.mpr (fun x hx => mem_image_of_mem _ (h.into x hx))
  obtain ⟨S,g,c,hs,hg,hg',h₁,h₂,h₃⟩ := rematch hr he hb M
  rw [card_image_of_injOn hi] at h₁ h₂ h₃
  let V := U.filter fun x => b x∈S
  have hv : V ⊆ U := filter_subset _ _
  have heq : V.image b=S := by
    unfold V
    rw [←filter_image (p:=fun y => y∈S),filter_mem_eq_inter,inter_eq_right.mpr hs]
  have hcard : V.card=S.card := (card_image_of_injOn (hi.mono hv)).symm.trans (congrArg _ heq)
  have hm : Set.MapsTo b ↑V ↑S := fun _ hx => (mem_filter.mp hx).2
  refine ⟨V,g ∘ b,c,⟨hv.trans h.source,hg.comp (hi.mono hv) hm,
    fun _ hx => (hg' _ (hm hx)).1,?_⟩,h₁,by omega,by omega⟩
  intro x hx
  have ha := flag_shift (h.offset _ (hv hx))
  have hh := horizontal_flag q i (hg' _ (hm hx)).2
  rw [mul_sub,←mul_assoc,←pow_succ'] at ha
  simpa [b] using (flag q (i+1)).add_mem hh ha

end Directions.Critical.ComplexGap.Tail
