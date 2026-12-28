module

public import Directions.NearMinimum.DilationRelative

/-!
# Two neighbours with different scales leave at most two choices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Dilations

open Corners Grid Views
open scoped Classical

variable {P S O X Y A B U V : Finset ℂ} {s : ℂ → ℝ} {p q x y u v z w a b : ℂ}
    {n r k c m L N K M T H W R : ℕ} {f : ℝ × ℂ} {i j l : ℂ × ℂ} {t α β : ℝ}
    {G : Finset (ℝ × ℂ)}

theorem pencil (hv : Valid s S) (hi : i ∈ S ×ˢ S)
    (hj : j ∈ links S s i) (hk : l ∈ links S s i) :
    (s j.2-s l.2) • i.1 = (s j.2 • j.1-s l.2 • l.1)+s i.1 • (j.2-l.2) := by
  have ha := (relation hv hi hj).2
  have hb := (relation hv hi hk).2
  simp only [sub_smul,smul_sub] at *
  linear_combination (norm:=abel) ha - hb

theorem at_most_two (hp : General X) {t : ℝ} (ht : t ≠ 0)
    (hs : ∀ x ∈ X, t • x = u+s x • v) : X.card ≤ 2 := by
  by_contra! hh
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hh
  have hd (y : ℂ) (hy : y ∈ X) : y-x = ((s y-s x)/t) • v := by
    apply smul_right_injective ℂ ht
    change t • (y-x) = t • (((s y-s x)/t) • v)
    rw [smul_sub,hs y hy,hs x hx,add_sub_add_left_eq_sub,smul_smul,mul_div_cancel₀ _ ht,sub_smul]
  have hne : v ≠ 0 := fun he => hxy.symm (sub_eq_zero.mp (by rw [hd y hy,he,smul_zero]))
  have h₁ : (s y-s x)/t ≠ 0 := fun he =>
    hxy.symm (sub_eq_zero.mp (by rw [hd y hy,he,zero_smul]))
  have h₂ : (s z-s x)/t ≠ 0 := fun he =>
    hxz.symm (sub_eq_zero.mp (by rw [hd z hz,he,zero_smul]))
  exact hyz (ray_unique hp hx hy hz h₁ h₂ hne (hd y hy) (hd z hz))

theorem codegree (hp : General S) (hv : Valid s S) (hn : s j.2 ≠ s l.2) :
    ((S ×ˢ S).filter fun i => j ∈ links S s i ∧ l ∈ links S s i).card ≤ 2 := by
  let A := (S ×ˢ S).filter fun i => j ∈ links S s i ∧ l ∈ links S s i
  have hx : A.image Prod.fst ⊆ S := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (mem_filter.mp hi).1).1
  have ht : Set.InjOn Prod.fst (↑A : Set (ℂ × ℂ)) := by
    intro i hi k hk he
    obtain ⟨hi,hj,_⟩ := mem_filter.mp hi
    obtain ⟨hk,hl,_⟩ := mem_filter.mp hk
    change i.1=k.1 at he
    have hh := (relation hv hk hl).2
    rw [←he,(relation hv hi hj).2] at hh
    exact Prod.ext he (sub_right_inj.mp (smul_right_injective ℂ (hv _ (mem_product.mp hi).1) hh))
  change A.card ≤ 2
  rw [←card_image_of_injOn ht]
  apply at_most_two (s:=s) (hp.mono hx) (u:=s j.2 • j.1-s l.2 • l.1)
    (v:=j.2-l.2) (sub_ne_zero.mpr hn)
  intro x h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨hi,hj,hl⟩ := mem_filter.mp hi
  exact pencil hv hi hj hl

end Dilations

end Directions
