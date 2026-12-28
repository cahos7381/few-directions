module

public import Directions.NearMinimum.LinearPairs
public import Directions.NearMinimum.LinearParaEq

/-!
# Chord grids on the two unbounded standard conics
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

open Grid Strips

variable {A T S : Finset ℂ} {p q : ℂ} {x y : ℂ → ℂ} {L D : ℕ}
  {i : ℂ × ℂ} {g F : ℂ → ℝ} {op : ℝ → ℝ → ℝ} {e : ℂ}

/-- Translation on the parabolic parameter or scaling on the hyperbolic
parameter. The excluded chart value is dealt with uniformly. -/
structure Frame (A : Finset ℂ) (g F : ℂ → ℝ) (op : ℝ → ℝ → ℝ) (e : ℂ) : Prop where
  re_inj : Set.InjOn re ↑A
  g_inj : Set.InjOn g ↑A
  act : ∀ u ∈ A, Function.Injective (op u.re)
  comm : ∀ u v, op u v = op v u
  chord : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → F (code (u-v)) = op u.re v.re
  recover : ∀ d, ‖d‖ = 1 → d ≠ e → ∀ d', ‖d'‖ = 1 → d' ≠ e → F d = F d' → d = d'
  sample : ∀ (u : ℂ), u ∈ A → ∀ (p : ℂ) (S : Finset ℂ) (x : ℂ → ℂ),
    (∀ d ∈ S, x d ∈ A ∧ fan p (x d) = d) → (∀ d ∈ S, g (x d) ≠ g p) →
      Curve S (fun d => op u.re (x d).re) F

theorem chart_inj {d d' : ℂ} (hd : ‖d‖ = 1) (hn : d ≠ -1)
    (hd' : ‖d'‖ = 1) (hn' : d' ≠ -1) (he : chart d = chart d') : d = d' :=
  (wrap_chart hd hn).symm.trans ((congrArg wrap he).trans (wrap_chart hd' hn'))

theorem sample_pullback {f z : ℂ → ℝ}
    (h : Curve (S.image fun d => (f d,z d)) Prod.fst Prod.snd) : Curve S f z := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨u,v,fun d hd => h _ (mem_image_of_mem (fun d => (f d,z d)) hd)⟩

theorem para_frame (ha : ∀ t ∈ A, Par t) : Frame A re chart (·+·) (-1) := by
  have hi : Set.InjOn re ↑A := fun _ hx _ hy => (ha _ hx).eq (ha _ hy)
  refine ⟨hi,hi,fun _ _ => add_right_injective _,add_comm,
    fun _ hx _ hy => (ha _ hx).slope (ha _ hy),fun _ hd hn _ hd' hn' => chart_inj hd hn hd' hn',?_⟩
  intro u hu p S x hx hn
  apply sample_pullback
  apply para (f := paraGraph u p)
  intro a h
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  have hh := para_sample (ha _ (hx _ hd).1) u (hn d hd)
  rw [add_comm]
  rw [show code (x d - p) = d from (hx _ hd).2] at hh
  exact hh

theorem hyper_frame (ha : ∀ t ∈ A, Hyp t) :
    Frame A im (fun d => chart (-d)) (·*·) 1 := by
  refine ⟨fun _ hx _ hy => (ha _ hx).eq (ha _ hy),
    fun _ hx _ hy => (ha _ hx).eq_of_im (ha _ hy),
    fun _ hx => mul_right_injective₀ (ha _ hx).re_ne_zero,mul_comm,
    fun _ hx _ hy => (ha _ hx).slope (ha _ hy),?_,?_⟩
  · intro d hd hn d' hd' hn' he
    exact neg_injective (chart_inj (by rwa [norm_neg]) (by simpa) (by rwa [norm_neg])
      (by simpa) he)
  intro u hu p S x hx hn
  apply sample_pullback
  apply hyper (f := hyperGraph u p)
  intro a h
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  have hh := hyper_sample (ha _ (hx _ hd).1) (ha _ hu) (hn d hd)
  rw [show code (x d - p) = d from (hx _ hd).2] at hh
  exact hh

def Track (T : Finset ℂ) (x y : ℂ → ℂ) (op : ℝ → ℝ → ℝ) (i : ℂ × ℂ) (a : Pt) : Prop :=
  ∃ d ∈ T, op i.1.re (x d).re = a.1 ∧ op i.2.re (y d).re = a.2

def Label (T A : Finset ℂ) (p : ℂ) (x : ℂ → ℂ) : Prop :=
  ∀ d ∈ T, x d ∈ A ∧ fan p (x d) = d

theorem Label.inj (hx : Label T A p x) : Set.InjOn x ↑T :=
  fun _ hd _ hd' he => (hx _ hd).2.symm.trans ((congrArg (fan p) he).trans (hx _ hd').2)

theorem Label.restrict (hx : Label T A p x) (hs : S ⊆ T) : Label S A p x :=
  fun _ hd => hx _ (hs hd)

theorem Frame.avoid (h : Frame A g F op e) (hx : Label T A p x) (u : ℂ) :
    ∃ S ⊆ T, T.card ≤ S.card+2 ∧
      (∀ d ∈ S, x d ≠ u) ∧ ∀ d ∈ S, g (x d) ≠ g p := by
  obtain ⟨W,hw,hc,hn⟩ := avoid_value hx.inj u
  have hi : Set.InjOn (fun d => g (x d)) ↑W := fun _ hd _ hd' he =>
    hx.inj (hw hd) (hw hd') (h.g_inj (hx _ (hw hd)).1 (hx _ (hw hd')).1 he)
  obtain ⟨S,hs,hc',hn'⟩ := avoid_value hi (g p)
  exact ⟨S,hs.trans hw,by omega,fun _ hd => hn _ (hs hd),hn'⟩

theorem Frame.cells (h : Frame A g F op e) (hp : p ∉ A)
    (hx : Label T A p x) (hy : Label T A q y) (hc : 7 ≤ T.card)
    (hl : 0 < L) (hi : i ∈ A ×ˢ A) :
    Cells T.card ((codes A).image F) L (Track T x y op) i := by
  obtain ⟨hu,hv⟩ := mem_product.mp hi
  obtain ⟨T₁,h₁,hc₁,hx₁,hx₂⟩ := h.avoid hx i.1
  obtain ⟨T₂,h₂,hc₂,hy₁,hy₂⟩ := h.avoid (hy.restrict h₁) i.2
  obtain ⟨S,h₃,hc₃,hn⟩ := avoid_value (Function.injective_id.injOn (s := (T₂ : Set ℂ))) e
  have ht := h₃.trans h₂
  have hs := ht.trans h₁
  have hd (d) (hd : d ∈ S) : ‖d‖ = 1 := by
    rw [←(hx _ (hs hd)).2]
    exact code_norm (sub_ne_zero.mpr (fun he => hp (he ▸ (hx _ (hs hd)).1)))
  have hw : ∀ w, ∃ d ∈ S, F d ≠ w := by
    intro w
    by_contra! he
    obtain ⟨d,hd',d',hd'',hne⟩ := one_lt_card.mp (show 1 < S.card by omega)
    exact hne (h.recover d (hd _ hd') (hn _ hd') d' (hd _ hd'') (hn _ hd'')
      ((he d hd').trans (he d' hd'').symm))
  apply cells_of_bridge hl (by omega) _ _ _
    (h.sample _ hu p S x (hx.restrict hs) (fun _ hd => hx₂ _ (ht hd)))
    (h.sample _ hv q S y (hy.restrict hs) (fun _ hd => hy₂ _ (h₃ hd))) hw
    (fun _ hd => ⟨_,hs hd,rfl,rfl⟩)
  · intro d hd
    have hdx := (hx _ (hs hd)).1
    exact mem_image.mpr ⟨_,code_sub_mem hu hdx (hx₁ _ (ht hd)).symm,
      h.chord _ hu _ hdx (hx₁ _ (ht hd)).symm⟩
  · intro d hd
    have hdy := (hy _ (hs hd)).1
    exact mem_image.mpr ⟨_,code_sub_mem hv hdy (hy₁ _ (h₃ hd)).symm,
      h.chord _ hv _ hdy (hy₁ _ (h₃ hd)).symm⟩
  intro d hd d' hd' he
  exact hx.inj (hs hd) (hs hd')
    (h.re_inj (hx _ (hs hd)).1 (hx _ (hs hd')).1 (h.act _ hu he))

variable {a b : Pt} {J : Finset (ℂ × ℂ)}

structure Samples (T : Finset ℂ) (J : Finset (ℂ × ℂ)) (x y : ℂ → ℂ)
    (op : ℝ → ℝ → ℝ) (a : Pt) (d : ℂ × ℂ → ℂ) : Prop where
  mem : ∀ i ∈ J, d i ∈ T
  first : ∀ i ∈ J, op i.1.re (x (d i)).re = a.1
  second : ∀ i ∈ J, op i.2.re (y (d i)).re = a.2

variable {d d' : ℂ × ℂ → ℂ}

theorem samples (h : ∀ i ∈ J, Track T x y op i a) :
    ∃ d, Samples T J x y op a d := by
  choose! d hd using fun i (hi : i ∈ J) =>
    (show ∃ t ∈ T, op i.1.re (x t).re = a.1 ∧ op i.2.re (y t).re = a.2 from h i hi)
  exact ⟨d,fun _ hi => (hd _ hi).1,fun _ hi => (hd _ hi).2.1,fun _ hi => (hd _ hi).2.2⟩

theorem Samples.diff (h : Frame A g F op e) (hx : Label T A p x) (hy : Label T A q y)
    (hj : J ⊆ A ×ˢ A) (hd : Samples T J x y op a d) (hd' : Samples T J x y op b d')
    (hne : a ≠ b) (hi : i ∈ J) : a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  obtain ⟨hu,hv⟩ := mem_product.mp (hj hi)
  have h₁ := hd.mem _ hi
  have h₂ := hd'.mem _ hi
  constructor
  · intro he
    have hh := h.act _ hu ((hd.first _ hi).trans (he.trans (hd'.first _ hi).symm))
    have ht := hx.inj h₁ h₂ (h.re_inj (hx _ h₁).1 (hx _ h₂).1 hh)
    exact hne (Prod.ext he (by rw [←hd.second i hi,←hd'.second i hi,ht]))
  intro he
  have hh := h.act _ hv ((hd.second _ hi).trans (he.trans (hd'.second _ hi).symm))
  have ht := hy.inj h₁ h₂ (h.re_inj (hy _ h₁).1 (hy _ h₂).1 hh)
  exact hne (Prod.ext (by rw [←hd.first i hi,←hd'.first i hi,ht]) he)

theorem Samples.inj (h : Frame A g F op e) (hx : Label T A p x) (hy : Label T A q y)
    (hj : J ⊆ A ×ˢ A) (hd : Samples T J x y op a d) (i) (hi : i ∈ J) (j) (hj' : j ∈ J)
    (he : (x (d i)).re = (x (d j)).re) (he' : (y (d i)).re = (y (d j)).re) : i = j := by
  obtain ⟨hu,hv⟩ := mem_product.mp (hj hi)
  obtain ⟨hu',hv'⟩ := mem_product.mp (hj hj')
  refine Prod.ext (h.re_inj hu hu' (h.act _ (hx _ (hd.mem _ hj')).1 ?_))
    (h.re_inj hv hv' (h.act _ (hy _ (hd.mem _ hj')).1 ?_))
  · rw [h.comm,h.comm _ j.1.re,hd.first j hj',←he,hd.first i hi]
  rw [h.comm,h.comm _ j.2.re,hd.second j hj',←he',hd.second i hi]

end LinearBound

end Directions
