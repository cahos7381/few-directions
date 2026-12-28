module

public import Directions.NearMinimum.OddFour
public import Directions.Occupancy.Shapes

/-!
# Elementary actions on the pentagon colourings

Simultaneously switching every sign negates the whole point set.
Evaluating at the inverse reflects it. Both preserve the local rules.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pentagon

open Symmetry

variable {n : ℕ} {x y c : ℂ} {f h : ℂ → Bool}

def reverse (f : ℂ → Bool) (z : ℂ) : Bool := f z⁻¹
def swap (f : ℂ → Bool) (z : ℂ) : Bool := !(f z)

theorem inv_puncture (ho : Odd n) (hx : x ∈ puncture n) : x⁻¹ ∈ puncture n :=
  mem_erase.mpr ⟨fun h => (mem_erase.mp hx).1 (inv_eq_one.mp h),
    inv_mem_roots ho.pos (mem_erase.mp hx).2⟩

theorem Paint.reverse (hf : Paint n f) (ho : Odd n) : Paint n (Pentagon.reverse f) := by
  constructor
  · intro x hx y hy
    rw [Pentagon.reverse,Pentagon.reverse,hf.local_pair _ (inv_puncture (by decide) hx)
      _ (inv_puncture (by decide) hy),inv_inj,← mul_inv,inv_eq_one]
  · intro x hx y hy hn he
    exact hf.constant _ (inv_mem_roots ho.pos hx) _ (inv_mem_roots ho.pos hy)
      (by rwa [inv_pow,Ne,inv_eq_one]) (by rw [inv_pow,inv_pow,he])
  intro x hx hn
  rw [Pentagon.reverse,Pentagon.reverse,inv_inv]
  exact (hf.opposite x hx hn).symm

theorem flip_eq {a b : Bool} : ((!a) = (!b)) ↔ a = b := by cases a <;> cases b <;> decide

theorem Paint.swap (hf : Paint n f) : Paint n (Pentagon.swap f) := by
  constructor
  · intro x hx y hy
    simp only [Pentagon.swap,flip_eq,hf.local_pair _ hx _ hy]
  · intro x hx y hy hn he
    simp only [Pentagon.swap,hf.constant x hx y hy hn he]
  intro x hx hn
  simpa only [Pentagon.swap,ne_eq,flip_eq] using hf.opposite x hx hn

theorem shell_card (ho : Odd n) (f : ℂ → Bool) : (shell n f).card = n-1 := by
  have hc := shape_size ho f
  rw [shape,card_insert_of_notMem (fun he => unit_ne (shell_unit ho f _ he) rfl)] at hc
  omega

theorem pick_nonzero (ho : Odd n) (hx : x ∈ puncture n) (f : ℂ → Bool) : pick f x ≠ 0 :=
  unit_ne (shell_unit ho f _ (mem_image_of_mem _ hx))

theorem pick_is (ho : Odd n) (hx : x ∈ puncture n) (h : ℂ → Bool) :
    pick f x ∈ shell n h ↔ f x = h x := by
  constructor
  · intro hm
    obtain ⟨y,hy,he⟩ := mem_image.mp hm
    have hsq : y^2 = x^2 := by rw [← pick_sq h y,← pick_sq f x,he]
    have : y = x := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right
      (fun e => roots_free ho _ (mem_erase.mp hx).2 (e ▸ (mem_erase.mp hy).2))
    subst y
    have hn := unit_ne (roots_unit ho.pos (mem_erase.mp hx).2)
    unfold pick at he
    have hne : -x ≠ x := fun e => hn (neg_eq_self.mp e)
    cases ef : f x <;> cases eh : h x <;> simp [ef,eh,hne,hne.symm] at he ⊢
  intro he
  exact mem_image.mpr ⟨x,hx,by simp only [pick,he]⟩

theorem shape_eq (he : ∀ x ∈ puncture n, f x = h x) : shape n f = shape n h := by
  unfold shape shell
  rw [image_congr (show ∀ x ∈ puncture n, pick f x = pick h x from
    fun x hx => by simp only [pick,he x hx])]

theorem pick_swap (f : ℂ → Bool) (x : ℂ) : pick (swap f) x = -pick f x := by
  unfold pick swap
  cases h : f x <;> simp

theorem swap_image (n : ℕ) (f : ℂ → Bool) :
    (shape n f).image (rotation (-1)) = shape n (swap f) := by
  simp only [shape,shell,image_insert,rotation_apply (neg_ne_zero.mpr one_ne_zero),
    mul_zero,image_image,Function.comp_def,neg_one_mul]
  congr 1
  exact image_congr (fun x _ => (pick_swap f x).symm)

theorem pick_reverse (ho : Odd n) (hx : x ∈ puncture n) (f : ℂ → Bool) :
    pick (reverse f) x⁻¹ = conj (pick f x) := by
  have h := inv_eq_of_mul_eq_one_right (unit_conj (roots_unit ho.pos (mem_erase.mp hx).2))
  rw [pick,reverse,inv_inv,pick]
  split <;> simp [h]

theorem reverse_image (ho : Odd n) (f : ℂ → Bool) :
    (shape n f).image (reflection 1) = shape n (reverse f) := by
  have hi : (puncture n).image (· ⁻¹) = puncture n := by
    ext x
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact inv_puncture ho hy
    intro hx
    exact mem_image.mpr ⟨_,inv_puncture ho hx,inv_inv _⟩
  rw [shape,shape,image_insert,reflection_apply one_ne_zero,map_zero,mul_zero,shell,shell,
    image_image]
  conv_rhs => rw [← hi,image_image]
  exact congrArg (insert (0 : ℂ)) (image_congr (fun x hx => by
    simp only [Function.comp_apply,reflection_apply one_ne_zero,one_mul,pick_reverse ho hx]))

theorem swap_class (n : ℕ) (f : ℂ → Bool) :
    affineClass (shape n (swap f)) = affineClass (shape n f) := by
  rw [← swap_image,affineClass_image]

theorem reverse_class (ho : Odd n) (f : ℂ → Bool) :
    affineClass (shape n (reverse f)) = affineClass (shape n f) := by
  rw [← reverse_image ho,affineClass_image]

end Pentagon

end Directions
