/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGProjection
public import Lehmer31.Complex.CGSteps

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! Noncommutativity yields at least as many cheap translations as maps. -/

abbrev Chart := ℂ × ℂ

def act (z : Chart) (x : ℂ) := z.1*x+z.2
def bracket (g z : Chart) := (g.1-1)*z.2-(z.1-1)*g.2
def Infinite (q : ℂ) : Prop := ∀ n : ℕ, 0<n → q^n≠1

structure Active (S : Finset Chart) : Prop where
  regular : ∀ z∈S, z.1≠0
  base : (1,0) ∈ S
  multiplier : ∃ g∈S, Infinite g.1
  crossing : ∃ u∈S, ∃ v∈S, bracket u v ≠ 0

variable {A : Finset ℂ} {S : Finset Chart} {g : Chart} {r : ℕ}

theorem Infinite.ne_one {q : ℂ} (h : Infinite q) : q≠1 :=
  fun he => h 1 (by decide) (by rw [he,one_pow])

theorem Active.cross (hs : Active S) (hg : g.1≠1) : ∃ z∈S, bracket g z ≠ 0 := by
  by_contra! hh
  obtain ⟨u,hu,v,hv,hn⟩ := hs.crossing
  apply hn
  apply mul_left_cancel₀ (sub_ne_zero.mpr hg)
  rw [mul_zero]
  have h₁ := hh u hu
  have h₂ := hh v hv
  unfold bracket at *
  linear_combination (u.1-1)*h₂ - (v.1-1)*h₁

theorem seed (hs : Active S) (h : ∀ z∈S, Near A r (act z)) :
    ∃ B : Finset ℂ, Moves A (36*r) B ∧ S.card ≤ B.card := by
  obtain ⟨g,hg,hg'⟩ := hs.multiplier
  obtain ⟨z,hz,hz'⟩ := hs.cross hg'.ne_one
  let X := S.image Prod.fst
  let Y := S.image (bracket g)
  have hx : 1<X.card := one_lt_card.mpr
    ⟨_,mem_image_of_mem _ hg,_,mem_image_of_mem _ hs.base,hg'.ne_one⟩
  have hy : 1<Y.card := one_lt_card.mpr
    ⟨_,mem_image_of_mem _ hz,_,mem_image_of_mem _ hg,by simpa [bracket] using hz'⟩
  have hv : S.card ≤ (X ×ˢ Y).card := by
    apply card_le_card_of_injOn (fun u => (u.1,bracket g u))
    · intro u hu
      change (u.1,bracket g u) ∈ X ×ˢ Y
      exact mem_product.mpr ⟨mem_image_of_mem Prod.fst (a:=u) hu,mem_image_of_mem _ hu⟩
    intro u _ v _ he
    change (u.1,bracket g u) = (v.1,bracket g v) at he
    have hh := (Prod.mk.inj he).1
    have ht : bracket g u = bracket g v := congrArg Prod.snd he
    unfold bracket at ht
    rw [hh,sub_left_inj] at ht
    exact Prod.ext hh (mul_left_cancel₀ (sub_ne_zero.mpr hg'.ne_one) ht)
  have hX (a : ℂ) (ha : a∈X) : Action A r a := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    exact ⟨_,hs.regular t ht,h t ht⟩
  have hY (b : ℂ) (hb : b∈Y) : Step A (4*r) b := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    exact Step.commutator (hs.regular t ht) (hs.regular g hg) (h g hg) (h t ht)
  obtain ⟨a,ha,b,hb,u,hu,v,hv',hi⟩ := separate hx hy
  let F := fun p : Chart => (a-b)*p.2 + 2*(u-v)*p.1
  refine ⟨(X ×ˢ Y).image F,?_,by rw [card_image_of_injOn hi];exact hv⟩
  intro c hc
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
  obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
  exact (Step.separated (hX a ha) (hX b hb) (hX _ hp₁) (hY u hu) (hY v hv') (hY _ hp₂)).mono
    (by omega)

end ComplexGap

end Directions.Critical
