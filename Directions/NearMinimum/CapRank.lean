module

public import Directions.NearMinimum.Caps

/-!
# A tangent intersection cutting off exactly k prescribed-by-count vertices

At a fixed vertex choose the more populated of the two open semicircles.
As the new point moves along the corresponding tangent ray, each vertex
on that side has its own positive time of contact.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Moving

open Chord

variable {A S : Finset ℂ} {k : ℕ} {p x y t d : ℂ}

theorem at_rank (f : ℂ → ℝ) (hi : Set.InjOn f (S : Set ℂ)) (hk : k < S.card) :
    ∃ u ∈ S, (S.filter fun x => f x < f u).card = k := by
  classical
  induction k generalizing S with
  | zero =>
    obtain ⟨u,hu,hmin⟩ := S.exists_min_image f (card_pos.mp hk)
    exact ⟨u,hu,card_eq_zero.mpr (eq_empty_of_forall_notMem (fun x hx =>
      (hmin _ (mem_filter.mp hx).1).not_gt (mem_filter.mp hx).2))⟩
  | succ k ih =>
    obtain ⟨u,hu,hmin⟩ := S.exists_min_image f (card_pos.mp (by omega))
    obtain ⟨v,hv,hc⟩ := ih (hi.mono (coe_subset.mpr (erase_subset u S)))
      (by rw [card_erase_of_mem hu];omega)
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    have hlt : f u < f v :=
      (hmin _ hv).lt_of_ne (fun e => hne (hi hv hu e.symm))
    refine ⟨v,hv,?_⟩
    have he : S.filter (fun x => f x < f v) =
        insert u ((S.erase u).filter (fun x => f x < f v)) := by
      ext x
      by_cases h : x = u
      · simp [h,hu,hlt]
      simp [h]
    rw [he,card_insert_of_notMem (by simp),hc]

theorem dot_le (hx : ‖x‖ = 1) (ht : ‖t‖ = 1) : (x*conj t).re ≤ 1 :=
  (abs_le.mp (abs_re_le_norm _)).2.trans_eq (by rw [norm_mul,norm_conj,hx,ht,one_mul])

theorem dot_lt (hx : ‖x‖ = 1) (ht : ‖t‖ = 1) (hn : x ≠ t) :
    (x*conj t).re < 1 := by
  refine (dot_le hx ht).lt_of_ne fun h => hn ?_
  have h' := projected_sq hx t
  rw [h,ht] at h'
  have he : x*conj t = 1 := Complex.ext h (by rw [one_im]; nlinarith)
  exact mul_right_cancel₀ (show conj t ≠ 0 by simpa using unit_ne ht) (he.trans (unit_conj ht).symm)

def side (A : Finset ℂ) (d : ℂ) := A.filter fun x => 0 < (x*conj d).re

theorem side_big (hA : Phase.UnitSet A) (ht : t ∈ A) (hk : 2*k+3 ≤ A.card) :
    ∃ d, (t*conj d).re = 0 ∧ k < (side A d).card := by
  let d := I*t
  have ht' := hA _ ht
  have hd (x) : (x*conj d).re = (x*conj t).im := by
    rw [show d = I*t by rfl,map_mul,conj_I,mul_comm (-I),←mul_assoc,mul_neg,neg_re,mul_I_re,neg_neg]
  have hz : (t*conj d).re = 0 := by rw [hd,unit_conj ht',one_im]
  by_cases h : k < (side A d).card
  · exact ⟨d,hz,h⟩
  refine ⟨-d,by rw [map_neg,mul_neg,neg_re,hz,neg_zero],?_⟩
  have hs : A ⊆ ({t,-t} : Finset ℂ) ∪ (side A d ∪ side A (-d)) := by
    intro x hx
    rcases lt_trichotomy 0 (x*conj d).re with hl|e|hl
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩))
    · have hi : (x*conj t).im = 0 := (hd _).symm.trans e.symm
      have he : (x*conj t).re^2 = (1 : ℝ)^2 := by
        have h1 := projected_sq (hA _ hx) t
        rwa [hi,ht',zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at h1
      have hc : conj t ≠ 0 := by simpa using unit_ne ht'
      apply mem_union_left
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hr|hr
      · have hx' : x*conj t = 1 := Complex.ext hr hi
        exact mem_insert.mpr (Or.inl (mul_right_cancel₀ hc (hx'.trans (unit_conj ht').symm)))
      have hx' : x*conj t = -1 := Complex.ext (by rw [neg_re,one_re,hr]) (by rw [neg_im,one_im,hi,neg_zero])
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr
        (mul_right_cancel₀ hc (by rw [hx',neg_mul,unit_conj ht']))))
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hx,by rw [map_neg,mul_neg,neg_re];linarith⟩))
  have hl := (card_le_card hs).trans (card_union_le ..)
  have hu := card_union_le (side A d) (side A (-d))
  have hc := card_le_two (a := t) (b := -t)
  omega

def slide (t d : ℂ) (s : ℝ) := t+s • d

def hit (t d x : ℂ) := (1-(x*conj t).re)/(x*conj d).re

theorem dot_slide (x t d : ℂ) (s : ℝ) :
    (x*conj (slide t d s)).re = (x*conj t).re + s*(x*conj d).re := by
  rw [slide,real_smul,map_add,map_mul,conj_ofReal,mul_add,add_re,
    mul_left_comm x (s : ℂ),re_ofReal_mul]


theorem slide_first (ht : ‖t‖ = 1) (hd : (t*conj d).re = 0) (s : ℝ) :
    Touch (slide t d s) t := by
  rw [contact ht,dot_slide,hd,mul_zero,add_zero,unit_conj ht,one_re]

theorem slide_second (hx : ‖x‖ = 1) (hd : 0 < (x*conj d).re) (t : ℂ) :
    Touch (slide t d (hit t d x)) x := by
  rw [contact hx,dot_slide,hit,div_mul_cancel₀ _ hd.ne']
  ring

theorem slide_cap (hA : Phase.UnitSet A) (ht : t ∈ A) {s : ℝ} (hs : 0 < s) :
    cap A (slide t d s) = (side A d).filter (fun x => hit t d x < s) := by
  ext x
  rw [mem_cap,dot_slide,mem_filter,side,mem_filter,hit]
  constructor
  · rintro ⟨hx,h⟩
    have hd : 0 < (x*conj d).re := by
      by_contra! hl
      linarith [dot_le (hA _ hx) (hA _ ht),mul_nonpos_of_nonneg_of_nonpos hs.le hl]
    exact ⟨⟨hx,hd⟩,(div_lt_iff₀ hd).mpr (by linarith)⟩
  rintro ⟨⟨hx,hd⟩,he⟩
  exact ⟨hx,by linarith [(div_lt_iff₀ hd).mp he]⟩

theorem focus_at (hA : Phase.UnitSet A) (hk : 3 ≤ A.card) (ht : t ∈ A)
    (hd : (t*conj d).re = 0) (hc : k < (side A d).card) : ∃ p, Focus A p k := by
  have hs (x) (hx : x ∈ side A d) :=
    slide_second (hA _ (mem_filter.mp hx).1) (mem_filter.mp hx).2 t
  have hn (x) (hx : x ∈ side A d) : x ≠ t := by
    intro e
    have h := (mem_filter.mp hx).2
    rw [e,hd] at h
    exact lt_irrefl _ h
  have hf := slide_first (hA _ ht) hd
  have hi : Set.InjOn (hit t d) ↑(side A d) := by
    intro x hx y hy he
    have hy' := hs y hy
    rw [←he] at hy'
    exact ((hf _).unique (hs _ hx) (hn _ hx).symm hy').resolve_left (hn _ hy) |>.symm
  obtain ⟨u,hu,hr⟩ := at_rank _ hi hc
  have hm := hs u hu
  have hu' := (mem_filter.mp hu).1
  have hdist : 0 < hit t d u := div_pos
    (sub_pos.mpr (dot_lt (hA _ hu') (hA _ ht) (hn u hu))) (mem_filter.mp hu).2
  have ho : ‖slide t d (hit t d u)‖ ≠ 1 := by
    intro e
    have he₁ := (contact (hA _ ht)).mp (hf (hit t d u))
    have he₂ := (contact (hA _ hu')).mp hm
    have h1 : t = slide t d (hit t d u) := by
      by_contra h;exact (dot_lt (hA _ ht) e h).ne he₁
    have h2 : u = slide t d (hit t d u) := by
      by_contra h;exact (dot_lt (hA _ hu') e h).ne he₂
    exact hn _ hu (h2.trans h1.symm)
  exact ⟨_,hA,hk,(hf _).outside (hA _ ht) ho,
    ⟨t,ht,u,hu',(hn u hu).symm,hf _,hm⟩,by rwa [slide_cap hA ht hdist]⟩

theorem choose_focus (hA : Phase.UnitSet A) (hk : 2*k+3 ≤ A.card) :
    ∃ p, Focus A p k := by
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨d,hd,hc⟩ := side_big hA ht hk
  exact focus_at hA (by omega) ht hd hc

end Moving

end Directions
