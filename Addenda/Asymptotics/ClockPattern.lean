/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.NearMinimum.DilationLayer
public import Mathlib.Tactic.LinearCombination

/-!
# Additive energy bounds a fixed three-particle clock pattern

We identify a particle with the complex number v + u I. A collision
at time t means u₁ − u₂ = t (v₁ − v₂). The first of three collision
times is free, and the other two differ from it by fixed nonzero
amounts. No general-position or global bound on directions is needed.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.ClockPattern

open Dilations

section Mixed

variable {ι τ : Type*}

def mixed (S : Finset ι) (f g : ι → τ) :=
  ((S ×ˢ S).filter fun z => f z.1 = g z.2).card

theorem mixed_sq (S : Finset ι) (f g : ι → τ) :
    mixed S f g ^ 2 ≤ energy S f * energy S g := by
  let C := S.image f ∪ S.image g
  have hf : ∀ x ∈ S, f x ∈ C := fun _ hx => mem_union_left _ (mem_image_of_mem _ hx)
  have hg : ∀ x ∈ S, g x ∈ C := fun _ hx => mem_union_right _ (mem_image_of_mem _ hx)
  have he : mixed S f g = ∑ u ∈ C, freq S f u * freq S g u := by
    unfold mixed
    rw [card_as_sum,sum_product]
    calc
      _ = ∑ x ∈ S, freq S g (f x) := by
        apply sum_congr rfl
        intro x _
        unfold freq
        rw [card_as_sum]
        exact sum_congr rfl fun _ _ => by simp only [eq_comm]
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to hf]
        apply sum_congr rfl
        intro u _
        rw [sum_congr rfl (fun _ hx => congrArg (freq S g) (mem_filter.mp hx).2),
          sum_const,smul_eq_mul]
        rfl
  rw [he,← freq_sq_sum hf,← freq_sq_sum hg]
  exact sum_mul_sq_le_sq_mul_sq ..

end Mixed

variable {P : Finset ℂ} {A : Finset (ℂ × ℂ)} {f g : ℂ →+ ℂ}

theorem diff_energy (P : Finset ℂ) (hf : Function.Injective f) :
    energy (P ×ˢ P) (fun z => f (z.1-z.2)) ≤ additive P := by
  let swap := fun t : (ℂ × ℂ) × (ℂ × ℂ) => ((t.1.1,t.2.2),(t.2.1,t.1.2))
  apply card_le_card_of_injOn swap
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h
    obtain ⟨hab,hcd,he⟩ := eq_mem.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    exact eq_mem.mpr ⟨mem_product.mpr ⟨ha,hd⟩,mem_product.mpr ⟨hc,hb⟩,
      sub_eq_sub_iff_add_eq_add.mp (hf he)⟩
  intro x _ y _ he
  simp only [swap,Prod.mk.injEq] at he
  exact Prod.ext (Prod.ext he.1.1 he.2.2) (Prod.ext he.2.1 he.1.2)

theorem shear_energy (P : Finset ℂ) (hf : Function.Injective f) (hg : Function.Injective g) :
    energy (P ×ˢ P) (fun z => f z.1+g z.2) ≤ additive P := by
  let F := fun z : ℂ × ℂ => f (z.1-z.2)
  let G := fun z : ℂ × ℂ => g (z.1-z.2)
  have hb : mixed (P ×ˢ P) F G ≤ additive P := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    exact (mixed_sq _ _ _).trans (by
      rw [sq]
      exact Nat.mul_le_mul (diff_energy P hf) (diff_energy P hg))
  refine le_trans ?_ hb
  let swap := fun t : (ℂ × ℂ) × (ℂ × ℂ) => ((t.1.1,t.2.1),(t.2.2,t.1.2))
  apply card_le_card_of_injOn swap
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h
    obtain ⟨hab,hcd,he⟩ := eq_mem.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha,hc⟩,mem_product.mpr ⟨hd,hb⟩⟩,?_⟩
    change f (a-c) = g (d-b)
    rw [map_sub,map_sub,sub_eq_sub_iff_add_eq_add,add_comm (g d)]
    exact he
  intro x _ y _ he
  simp only [swap,Prod.mk.injEq] at he
  exact Prod.ext (Prod.ext he.1.1 he.2.2) (Prod.ext he.1.2 he.2.1)

/-- Three fixed injective linear maps produce at most sqrt(n E₊) triples.
Injectivity of the third map is unnecessary for counting initial pairs. -/
theorem pair_bound (h : ℂ → ℂ) (hf : Function.Injective f) (hg : Function.Injective g)
    (hs : A ⊆ P ×ˢ P) (he : ∀ z ∈ A, ∃ w ∈ P, f z.1 + g z.2 = h w) :
    A.card ^ 2 ≤ P.card * additive P := by
  let H := fun z : ℂ × ℂ => f z.1 + g z.2
  have hi : A.image H ⊆ P.image h := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨w,hw,he⟩ := he _ hz
    exact mem_image.mpr ⟨w,hw,he.symm⟩
  exact (image_bound A H).trans (Nat.mul_le_mul ((card_le_card hi).trans card_image_le)
    ((energy_sub hs H).trans (shear_energy P hf hg)))

def shear (a b : ℝ) : ℂ →+ ℂ where
  toFun z := ⟨a*z.re,a*z.im + b*z.re⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' z w := by apply Complex.ext <;> simp <;> ring

theorem shear_injective {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Function.Injective (shear a b) := by
  intro z w he
  have h₁ : a*z.re = a*w.re := congrArg Complex.re he
  have h₂ : a*z.im+b*z.re = a*w.im+b*w.re := congrArg Complex.im he
  have hr := mul_left_cancel₀ ha h₁
  rw [hr] at h₂
  exact Complex.ext hr (mul_left_cancel₀ ha (add_right_cancel h₂))

def meets (t : ℝ) (x y : ℂ) : Prop := x.im-y.im = t*(x.re-y.re)

theorem relation {x y z : ℂ} {t a b : ℝ}
    (h₁ : meets t x y) (h₂ : meets (t+a) x z) (h₃ : meets (t+b) y z) :
    shear a (a*b) x + shear (-b) (-(a*b)) y = shear (a-b) 0 z := by
  unfold meets at *
  apply Complex.ext
  · change a*x.re + -b*y.re = (a-b)*z.re
    linear_combination h₁ - h₂ + h₃
  change a*x.im+a*b*x.re+(-b*y.im+-(a*b)*y.re) = (a-b)*z.im+0*z.re
  linear_combination (t+a+b)*h₁ - (t+b)*h₂ + (t+a)*h₃

theorem clock_pairs {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : A ⊆ P ×ˢ P)
    (he : ∀ q ∈ A, ∃ z ∈ P, ∃ t : ℝ,
      meets t q.1 q.2 ∧ meets (t+a) q.1 z ∧ meets (t+b) q.2 z) :
    A.card ^ 2 ≤ P.card * additive P := by
  apply pair_bound (shear (a-b) 0) (shear_injective ha (a*b))
    (shear_injective (neg_ne_zero.mpr hb) (-(a*b))) hs
  intro q hq
  obtain ⟨z,hz,t,h₁,h₂,h₃⟩ := he _ hq
  exact ⟨z,hz,relation h₁ h₂ h₃⟩

end Directions.ClockPattern
