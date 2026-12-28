module

public import Directions.NearMinimum.PaintActions

/-!
# No hidden rotation of a painted polygon

The squares of its outer vertices fill all n-th roots except one.
A motion of the configuration fixes the hole, forcing its multiplier
to be 1 or −1. Fixing one internal colour then excludes −1.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pentagon

open Symmetry

variable {n : ℕ} {x y c : ℂ} {f h : ℂ → Bool} {F : PlaneMap}

theorem sq_puncture (ho : Odd n) (hx : x ∈ puncture n) : x^2 ∈ puncture n := by
  have h := (mem_erase.mp hx).2
  rw [pow_two]
  exact mem_erase.mpr ⟨fun he => inv_ne ho hx (inv_eq_of_mul_eq_one_right he),
    mul_mem_roots ho.pos h h⟩

theorem shell_squares (ho : Odd n) (f : ℂ → Bool) :
    (shell n f).image (· ^ 2) = puncture n := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    rw [pick_sq]
    exact sq_puncture ho hz
  rw [(shell_free ho f).squares_card (Subset.refl _),shell_card ho,card_puncture ho.pos]

theorem maps_shell (hF : F 0 = 0) (hs : (shape n f).image F = shape n h) (ho : Odd n)
    (hx : x ∈ shell n f) : F x ∈ shell n h := by
  have hmem : F x ∈ shape n h := by rw [← hs]; exact mem_image_of_mem _ (mem_insert_of_mem hx)
  exact (mem_insert.mp hmem).resolve_left (fun he =>
    unit_ne (shell_unit ho f _ hx) (F.injective (he.trans hF.symm)))

theorem multiplier (ho : Odd n) (hn : 5 < n) (hc : c ≠ 0)
    (hs : (shape n f).image (rotation c) = shape n h) : c = 1 ∨ c = -1 := by
  have hp (x) (hx : x ∈ puncture n) : c^2*x ∈ puncture n := by
    rw [← shell_squares ho f] at hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have hy' := maps_shell (by rw [rotation_apply hc,mul_zero]) hs ho hy
    rw [rotation_apply hc] at hy'
    rw [← mul_pow,← shell_squares ho h]
    exact mem_image_of_mem _ hy'
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (puncture n).card by rw [card_puncture ho.pos]; omega)
  have ht' := (mem_erase.mp ht).2
  have hu : c^2 ∈ roots n := by
    have hz := mul_mem_roots ho.pos (mem_erase.mp (hp _ ht)).2 (inv_mem_roots ho.pos ht')
    rwa [mul_inv_cancel_right₀ (unit_ne (roots_unit ho.pos ht'))] at hz
  have he : c^2 = 1 := by
    by_contra hh
    have hx : (c^2)⁻¹ ∈ puncture n :=
      mem_erase.mpr ⟨fun e => hh (inv_eq_one.mp e),inv_mem_roots ho.pos hu⟩
    exact (mem_erase.mp (hp _ hx)).1 (mul_inv_cancel₀ (pow_ne_zero _ hc))
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans (one_pow 2).symm)

theorem colour_rotation (ho : Odd n) (hn : 5 < n) (hc : c ≠ 0)
    (hs : (shape n f).image (rotation c) = shape n h)
    (hx : x ∈ puncture n) (he : f x = h x) :
    ∀ z ∈ puncture n, f z = h z := by
  have hm := fun z (hz : z ∈ puncture n) =>
    maps_shell (by rw [rotation_apply hc,mul_zero]) hs ho (mem_image_of_mem (pick f) hz)
  rcases multiplier ho hn hc hs with rfl | rfl
  · intro z hz
    exact (pick_is ho hz h).mp (by simpa using hm z hz)
  have h' := hm x hx
  rw [rotation_apply hc,neg_one_mul,← pick_swap] at h'
  have he' := (pick_is ho hx h).mp h'
  rw [swap,he] at he'
  cases h x <;> simp_all

def Fixed (f : ℂ → Bool) (x y : ℂ) : Prop := f x = true ∧ f y = true

theorem fixed_rigid (ho : Odd n) (hd : 5 ∣ n) (hn : 5 < n)
    (hf : Paint n f) (hh : Paint n h) (hx : x ∈ puncture 5)
    (hy : y ∈ roots n) (hy' : y^5 ≠ 1) (ha : Fixed f x y) (hb : Fixed h x y)
    (he : affineClass (shape n f) = affineClass (shape n h)) :
    ∀ z ∈ puncture n, f z = h z := by
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  have hi := (hf.valid ho hd hn).2.1
  have hi' := (hh.valid ho hd hn).2.1
  have h0 : F 0 = 0 := by
    by_contra hn
    apply hi.not_vertex
    rw [← vertex_iff F,hF]
    exact hi'.vertex (by rw [← hF]; exact mem_image_of_mem _ hi.1) hn
  have hc : F 1 ≠ 0 := h0 ▸ F.injective.ne one_ne_zero
  have hp := five_puncture hd ho.pos hx
  rcases orthogonal F h0 (by rw [shell_card ho f];omega)
    (shell_unit ho f) (fun _ hz => shell_unit ho h _ (maps_shell h0 hF ho hz)) with he|he
  · rw [he] at hF
    exact colour_rotation ho hn hc hF hp (ha.1.trans hb.1.symm)
  have hfg : (shape n (reverse f)).image (rotation (F 1)) = shape n h := by
    rw [← reverse_image ho,image_image,← hF]
    apply image_congr
    intro z _
    rw [Function.comp_apply,reflection_apply one_ne_zero,one_mul,rotation_apply hc]
    exact (reflection_apply hc z).symm.trans (congrArg (fun G : PlaneMap => G z) he.symm)
  have ht : reverse f x = h x := by
    have hxn := unit_ne (roots_unit (by decide : 0 < 5) (mem_erase.mp hx).2)
    have hh' := (hf.local_pair _ hx _ (inv_puncture (by decide) hx)).mpr
      (Or.inr (mul_inv_cancel₀ hxn))
    exact hh'.symm.trans (ha.1.trans hb.1.symm)
  have hr := colour_rotation ho hn hc hfg hp ht y (foreign hy hy')
  exact (hf.opposite _ hy hy' ((ha.2.trans hb.2.symm).trans hr.symm)).elim


/-- Each affine class has a representative with two specified true signs. -/
theorem Paint.fixed (hf : Paint n f) (ho : Odd n) (hx : x ∈ puncture 5)
    (hy : y ∈ roots n) (hy' : y^5 ≠ 1) :
    ∃ h, Paint n h ∧ Fixed h x y ∧ affineClass (shape n h) = affineClass (shape n f) := by
  obtain ⟨f',hf',ha,he⟩ : ∃ q, Paint n q ∧ q x = true ∧
      affineClass (shape n q) = affineClass (shape n f) := by
    by_cases h : f x = true
    · exact ⟨f,hf,h,rfl⟩
    exact ⟨Pentagon.swap f,hf.swap,by simp [Pentagon.swap,h],swap_class ..⟩
  by_cases h : f' y = true
  · exact ⟨f',hf',⟨ha,h⟩,he⟩
  have hxn := unit_ne (roots_unit (by decide : 0 < 5) (mem_erase.mp hx).2)
  have hh := (hf'.local_pair _ hx _ (inv_puncture (by decide) hx)).mpr
    (Or.inr (mul_inv_cancel₀ hxn))
  refine ⟨Pentagon.reverse f',hf'.reverse ho,⟨hh.symm.trans ha,?_⟩,(reverse_class ho f').trans he⟩
  have he' := hf'.opposite y hy hy'
  unfold Pentagon.reverse
  cases a : f' y⁻¹ <;> simp_all

end Pentagon

end Directions
