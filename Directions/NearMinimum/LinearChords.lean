module

public import Directions.NearMinimum.LinearGrid
public import Directions.Occupancy.GridCircle
public import Directions.Occupancy.GridPara
public import Directions.Occupancy.GridHyper

/-!
# How many directions from an external point are chord directions?
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

open Grid Strips
open scoped Pointwise

variable {P A : Finset ℂ} {p : ℂ} {D a z t : ℕ}

theorem Size.doubling (h : Size D a z) (m : ℕ) (he : m ≤ z+a) :
    m^2 ≤ 9*D^2*a^2 := by
  have h₁ := Nat.mul_le_mul_right a h.pos
  have h₂ : m ≤ 3*D*a := by linarith only [h₁,h.upper,he]
  exact (Nat.pow_le_pow_left h₂ 2).trans_eq (by ring)

def old (A : Finset ℂ) (p : ℂ) := (A.image (fan p)) ∩ codes A

theorem old_hits (A : Finset ℂ) (p : ℂ) :
    ∃ T ⊆ A, (old A p).card ≤ T.card ∧ Set.InjOn (fan p) ↑T ∧
      ∀ x ∈ T, fan p x ∈ codes A := by
  choose! f hf using fun d (hd : d ∈ old A p) => mem_image.mp (mem_inter.mp hd).1
  have hi : Set.InjOn f ↑(old A p) := fun x hx y hy he =>
    (hf _ hx).2.symm.trans ((congrArg (fan p) he).trans (hf _ hy).2)
  refine ⟨(old A p).image f,image_subset_iff.mpr (fun _ h => (hf _ h).1),
    (card_image_of_injOn hi).ge,?_,?_⟩
  · intro x hx y hy he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨e,he',rfl⟩ := mem_image.mp hy
    exact congrArg f ((hf d hd).2.symm.trans (he.trans (hf e he').2))
  intro x hx
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
  rw [(hf _ hd).2]
  exact (mem_inter.mp hd).2

theorem old_circle (h : Size D A.card (codes A).card)
    (hu : ∀ x ∈ A, ‖x‖ = 1)
    (hp' : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    8*D*(old A p).card ≤ (codes A).card := by
  obtain ⟨T,hT,ht,hi,hf⟩ := old_hits A p
  by_cases h₀ : T.card < 3
  · have := Nat.mul_le_mul_left (8*D) (by omega : (old A p).card ≤ 3)
    have h₁ := Nat.pow_le_pow_right h.pos (by decide : 1 ≤ 2)
    rw [pow_one] at h₁
    linarith only [this,h₁,h.span,Nat.zero_le D]
  have hk (S : Finset ℂˣ) (he : coords S = A) : (S*S).card^2 ≤ 9*D^2*S.card^2 := by
    have h₁ : S.card = A.card := (card_coords S).symm.trans (congrArg card he)
    have h₂ : (restricted S).card = (codes A).card := by
      rw [←he];exact (card_codes_units (he.symm ▸ hu)).symm
    have h₃ := full_card_le S
    rw [h₁,h₂] at h₃
    rw [h₁]
    exact h.doubling _ h₃
  obtain ⟨B,hb,hb',U,V,hU,hV,hF⟩ := circle_family_of_hits hi hu hp' ho hT hf
    (show T.card-3+3 ≤ T.card by omega) hk
  exact h.chord (card_product A B) hb hb' hU hV hF (by omega)

theorem old_open (h : Size D A.card (codes A).card)
    (hi : Set.InjOn re ↑A) (g : ℂ → ℝ) (hg' : Set.InjOn g ↑A)
    (op : ℝ → ℝ → ℝ) (F : ℂ → ℝ) (E : Finset ℝ)
    (hch : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → F (code (x-y)) = op x.re y.re)
    (hd' : ∀ d ∈ E, ∃ x ∈ A, ∃ y ∈ A, op x.re y.re = d)
    (hsub : ∀ d ∈ codes A, F d ∈ E)
    (hinj : ∀ u ∈ A, Function.Injective (op u.re))
    (hB : E.card^2 ≤ 9*D^2*(A.image re).card^2 →
      ∃ B ⊆ A.image re, B.Nonempty ∧ ∃ Y : Finset ℝ, Y.card ≤ 9*D^2*B.card ∧
        ∀ v ∈ B, ∀ d ∈ E, op v d ∈ Y)
    (R : Pt → Pt → Prop)
    (hr : ∀ t ∈ A, g t ≠ g p → fan p t ∈ codes A →
      ∀ u ∈ A, ∀ v ∈ A, R (u.re,v.re) (op u.re t.re,op v.re (F (fan p t))))
    (hc : ∀ i : Pt, ∀ S : Finset Pt, (∀ a ∈ S, R i a) → Curve S Prod.fst Prod.snd)
    (hpair : TwoPerPair R (A.image re ×ˢ A.image re)) :
    8*D*(old A p).card ≤ (codes A).card := by
  obtain ⟨T,hT,ht,_,hf⟩ := old_hits A p
  obtain ⟨B,hb,hb',Y,hy,r,hT',hF⟩ := open_family h.doubling hT hf hi g hg' op F E hch hd' hsub
    hinj hB R hr hc hpair
  exact h.chord (by rw [card_product,card_image_of_injOn hi]) hb hb' card_image_le hy hF
    (by omega)

theorem old_parabola (h : Size D A.card (codes A).card) (ha : ∀ x ∈ A, Par x)
    (he : ¬Par p) :
    8*D*(old A p).card ≤ (codes A).card := by
  have hn := h.giant
  let U := A.image re
  have hi : Set.InjOn re ↑A := fun _ hx _ hy => (ha _ hx).eq (ha _ hy)
  have hc : U.card = A.card := card_image_of_injOn hi
  refine old_open h
    hi re hi (·+·) chart (U+U) (fun _ hx _ hy => (ha _ hx).slope (ha _ hy))
    ?_ (fun _ hd => SecondGrid.para_chord ha hd) (fun _ _ => add_right_injective _)
    ?_ (Pole p) ?_ ?_ (Pole.pair he _)
  · intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact ⟨u,hu,v,hv,rfl⟩
  · intro hk
    obtain ⟨B,hb,hb',ht⟩ := small_sum_axis (show U.Nonempty from card_pos.mp (by omega)) hk
    exact ⟨_,hb,hb',_,ht,fun _ h _ h' => add_mem_add h h'⟩
  · intro t ht hne _ u _ v _
    have hh := (SecondGrid.shift_at (p := p) (ha _ ht) u v hne).eq
    simp only [SecondGrid.shift] at hh
    unfold Pole
    dsimp
    linear_combination hh
  exact fun i _ h => para (fun _ hx => (h _ hx).sample he)

theorem old_hyperbola (h : Size D A.card (codes A).card) (ha : ∀ x ∈ A, Hyp x)
    (he : ¬Hyp p) (hp0 : p ≠ 0) :
    8*D*(old A p).card ≤ (codes A).card := by
  have hn := h.giant
  let U := A.image re
  have hi : Set.InjOn re ↑A := fun _ hx _ hy => (ha _ hx).eq (ha _ hy)
  have hc : U.card = A.card := card_image_of_injOn hi
  have hu : ∀ u ∈ U, u ≠ 0 := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact (ha x hx).re_ne_zero
  refine old_open h
    hi im (fun _ hx _ hy => (ha _ hx).eq_of_im (ha _ hy)) (·*·) (fun t => chart (-t)) (U*U)
    (fun _ hx _ hy => (ha _ hx).slope (ha _ hy))
    ?_ (fun _ hd => SecondGrid.hyper_chord ha hd)
    (fun _ hx => mul_right_injective₀ (ha _ hx).re_ne_zero)
    ?_ (Scaled p) ?_ ?_ (Scaled.pair he hp0 hu)
  · intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact ⟨u,hu,v,hv,rfl⟩
  · intro hk
    obtain ⟨B,hb,hb',ht⟩ := product_axis hu (card_pos.mp (by omega)) hk
    exact ⟨_,hb,hb',_,ht,fun _ h _ h' => mul_mem_mul h h'⟩
  · intro t ht hne hf u hu' v hv
    refine ⟨mul_ne_zero (ha _ hv).re_ne_zero ?_,
      SecondGrid.dilate_at (ha _ ht) (ha _ hu') (ha _ hv) hne⟩
    obtain ⟨x,hx,y,hy,hxy⟩ := mem_mul.mp (SecondGrid.hyper_chord ha hf)
    exact hxy ▸ mul_ne_zero (hu _ hx) (hu _ hy)
  exact fun i _ h => hyper (f := scale p i) (fun _ hx => (h _ hx).2)

end LinearBound

end Directions
