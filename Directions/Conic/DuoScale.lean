module

public import Directions.Conic.DuoCommon
public import Directions.NearMinimum.LinearModel

/-!
# An exact one-sided perturbation of an odd polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open Filter Topology Third
variable {h : ℕ} {x y z u v : ℂ} {r : ℝ}

theorem not_neg (hh : 0 < h) (ho : Odd h) (hx : x ∈ roots h) (hy : y ∈ roots h) :
    x ≠ -y := by
  intro he
  rw [mem_roots hh,he,ho.neg_pow,(mem_roots hh).mp hy] at hx
  norm_num at hx

theorem roots_separate (hh : 0 < h) (ho : Odd h) :
    Set.InjOn code ↑(roots h) := by
  intro x hx y hy he
  rw [code_unit (roots_unit hh hx),code_unit (roots_unit hh hy)] at he
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (not_neg hh ho hx hy)

theorem square_all (hh : 0 < h) (ho : Odd h) : (roots h).image code = roots h := by
  apply eq_of_subset_of_card_le _ (card_image_of_injOn (roots_separate hh ho)).ge
  intro d hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  rw [code_unit (roots_unit hh hx),pow_two]
  exact mul_mem_roots hh hx hx

def near : Filter ℝ := 𝓝[<] 1

instance : near.NeBot := by unfold near;infer_instance

theorem less : ∀ᶠ t in near, t < 1 := self_mem_nhdsWithin

theorem above {a : ℝ} (ha : a < 1) : ∀ᶠ t in near, a < t :=
  mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)

theorem positive : ∀ᶠ t in near, 0 < t := above zero_lt_one

theorem triple {f : ℝ → Prop} (hf : ∃ᶠ t in near, f t) :
    ∃ a b c : ℝ, a < b ∧ b < c ∧ f a ∧ f b ∧ f c := by
  obtain ⟨a,ha,ha'⟩ := (hf.and_eventually less).exists
  obtain ⟨b,hb,h₁,hb'⟩ := (hf.and_eventually ((above ha').and less)).exists
  obtain ⟨c,hc,h₂⟩ := (hf.and_eventually (above hb')).exists
  exact ⟨a,b,c,h₁,h₂,ha,hb,hc⟩

theorem distance (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hr : 0 < r) (hr' : r < 1) :
    x + r • y ≠ 0 := by
  intro h
  have he := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg,norm_smul,hx,hy,Real.norm_eq_abs,abs_of_pos hr] at he
  linarith

def mixed (r : ℝ) (t : ℂ × ℂ) := code (t.1 + r • t.2)

theorem perturb (hh : 0 < h) (ho : Odd h) :
    ∀ᶠ t in near, Set.InjOn (mixed t) ↑(roots h ×ˢ roots h) := by
  let S := roots h ×ˢ roots h
  suffices ∀ᶠ t in near, ∀ x ∈ S, ∀ y ∈ S, mixed t x = mixed t y → x = y from
    this.mono fun _ h _ hx _ hy => h _ hx _ hy
  refine (eventually_all_finset S).mpr ?_
  rintro ⟨x,y⟩ hxy
  refine (eventually_all_finset S).mpr ?_
  rintro ⟨u,v⟩ huv
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  by_contra ht
  rw [not_eventually] at ht
  push Not at ht
  have he (r : ℝ) (hp : 0 < r) (hl : r < 1)
      (hc : mixed r (x,y) = mixed r (u,v)) :
      det y v*r^2 + (det x v+det y u)*r + det x u = 0 := by
    have eq := (code_eq_iff_det (distance (roots_unit hh hx) (roots_unit hh hy) hp hl)
      (distance (roots_unit hh hu) (roots_unit hh hv) hp hl)).mp hc
    simp only [det,add_re,add_im,smul_re,smul_im,smul_eq_mul] at eq ⊢
    linear_combination eq
  obtain ⟨a,b,c,hab,hbc,⟨⟨ha,hne⟩,ha',ha''⟩,⟨⟨hb,_⟩,hb',hb''⟩,⟨⟨hc,_⟩,hc',hc''⟩⟩ :=
    triple (ht.and_eventually (positive.and less))
  obtain ⟨h₁,_,h₂⟩ := Grid.quadratic_vanish hab.ne (hab.trans hbc).ne hbc.ne
    (he _ ha' ha'' ha) (he _ hb' hb'' hb) (he _ hc' hc'' hc)
  have hin := roots_separate hh ho
  exact hne (Prod.ext (hin hx hu ((code_eq_iff_det (unit_ne (roots_unit hh hx))
    (unit_ne (roots_unit hh hu))).mpr h₂)) (hin hy hv ((code_eq_iff_det
      (unit_ne (roots_unit hh hy)) (unit_ne (roots_unit hh hv))).mpr h₁)))

end Duo

end Directions
