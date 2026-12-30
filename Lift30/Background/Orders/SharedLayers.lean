module

public import Lift30.Background.Orders.SharedQuotient
public import Lift30.Background.Structure.StableBudget

/-!
# A common polygon order for two dense conic traces
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third
open scoped Pointwise

variable {A B S : Finset ℂ} {u v : ℂ} {h : ℕ} {f : ℂ → Prop}

theorem Thin.circle_only (c : Thin A B) (hf : Standard f)
    (hs : ∀ x ∈ A ∪ B, f x) : f = (fun z => ‖z‖ = 1) := by
  rcases hf with hf|hf|hf
  · exact hf
  · subst f
    have ht := (para hs).no_open subset_union_left subset_union_right c
    have := para_lower (A := A) (fun _ hx => hs _ (mem_union_left _ hx))
    omega
  subst f
  have ht := (hyper hs).no_open subset_union_left subset_union_right c
  have := hyper_lower (A := A) (fun _ hx => hs _ (mem_union_left _ hx))
  omega

theorem phase_of_group {H : Finset ℂˣ} (hg : IsFiniteSubgroup H)
    (hu : ∀ x ∈ A, ‖x‖ = 1) (ha : A.Nonempty)
    (hd : (A.image lift)/(A.image lift) = H) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ A ⊆ layer H.card u := by
  obtain ⟨u,h⟩ := ha
  have ht := shift_in (mem_image_of_mem (lift (K := ℂ)) h)
  rw [hd] at ht
  refine ⟨u,hu u h,?_⟩
  intro x hx
  have he := mem_coords.mpr (ht (mem_image_of_mem lift hx))
  rw [hg.coords_translate,lift_val (unit_ne (hu u h)),lift_val (unit_ne (hu x hx))] at he
  exact he

structure Layers (A B : Finset ℂ) (h : ℕ) (u v : ℂ) : Prop where
  pos : 0 < h
  unit : ‖u‖ = 1
  unit' : ‖v‖ = 1
  left : A ⊆ layer h u
  right : B ⊆ layer h v
  dense : h+4 < 2*A.card
  dense' : h+4 < 2*B.card

theorem Thin.layers (c : Thin A B) (hu : ∀ x ∈ A ∪ B, ‖x‖ = 1) :
    ∃ h u v, Layers A B h u v := by
  let p := circle hu
  have a := p.dense subset_union_left subset_union_right c
  have b := p.dense subset_union_right subset_union_left c.swap
  have hl : (A.image p.point).card = A.card :=
    card_image_of_injOn (p.inj.mono (coe_subset.mpr subset_union_left))
  have hr : (B.image p.point).card = B.card :=
    card_image_of_injOn (p.inj.mono (coe_subset.mpr subset_union_right))
  have h₁ := c.left
  have h₂ := c.right
  have hg := a.group b (card_pos.mp (by omega))
  have he := Subset.antisymm a.sub b.sub
  obtain ⟨u,hx,hs⟩ := phase_of_group (A := A) hg (fun _ h => hu _ (mem_union_left _ h))
    (card_pos.mp (by omega)) rfl
  obtain ⟨v,hy,ht⟩ := phase_of_group (A := B) hg (fun _ h => hu _ (mem_union_right _ h))
    (card_pos.mp (by omega)) he.symm
  refine ⟨_,u,v,card_pos.mpr hg.nonempty,hx,hy,hs,ht,?_,?_⟩
  · rw [he,←hl]
    exact b.small a (by omega)
  rw [←hr]
  exact a.small b (by omega)

theorem Layers.swap (a : Layers A B h u v) : Layers B A h v u :=
  ⟨a.pos,a.unit',a.unit,a.right,a.left,a.dense',a.dense⟩

theorem Layers.angles (a : Layers A B h u v) :
    crossCodes A B = layer h (-(u*v)) := by
  have hu := unit_ne a.unit
  have hv := unit_ne a.unit'
  have hw : ‖-(u*v)‖ = 1 := by rw [norm_neg,norm_mul,a.unit,a.unit',one_mul]
  have ux (x) (hx : x ∈ A) := layer_unit a.pos a.unit (a.left hx)
  have uy (y) (hy : y ∈ B) := layer_unit a.pos a.unit' (a.right hy)
  apply Subset.antisymm
  · intro d hd
    obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_cross.mp hd
    rw [code_chord (ux _ hx) (uy _ hy) hn,mem_layer a.pos (unit_ne hw),←neg_one_mul,
      ←neg_one_mul (u*v),mul_pow,mul_pow,mul_pow,mul_pow,
      (mem_layer a.pos hu).mp (a.left hx),(mem_layer a.pos hv).mp (a.right hy)]
  intro d hd
  have hn : d ≠ 0 := unit_ne (layer_unit a.pos hw hd)
  have he : (-d)^h = u^h*v^h := by
    rw [←mul_pow]
    have hz := (mem_layer a.pos (unit_ne hw)).mp hd
    rw [←neg_one_mul,mul_pow,hz,←mul_pow]
    simp
  let g := fun y : ℂ => -d/y
  have hg : Set.InjOn g ↑B := by
    intro x hx y hy hxy
    have e := (div_eq_div_iff (unit_ne (uy x hx)) (unit_ne (uy y hy))).mp hxy
    exact (mul_left_cancel₀ (neg_ne_zero.mpr hn) e).symm
  have hs : B.image g ⊆ layer h u := by
    apply image_subset_iff.mpr
    intro y hy
    rw [mem_layer a.pos hu]
    unfold g
    rw [div_pow,he,(mem_layer a.pos hv).mp (a.right hy),mul_div_cancel_right₀ _
      (pow_ne_zero _ hv)]
  let T := A ∩ B.image g
  have ht : 2 < T.card := by
    have hc := card_union_add_card_inter A (B.image g)
    have hl := card_le_card (union_subset a.left hs)
    rw [card_layer a.pos hu] at hl
    rw [card_image_of_injOn hg] at hc
    have := a.dense
    have := a.dense'
    unfold T
    omega
  by_contra hm
  have hq (x) (hx : x ∈ T) : x^2 = -d := by
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    obtain ⟨y,hy,e⟩ := mem_image.mp hx'
    have hy' : x*y = -d := by rw [←e];exact div_mul_cancel₀ _ (unit_ne (uy _ hy))
    have h : x = y := by
      by_contra h
      apply hm
      exact mem_cross.mpr ⟨_,hx,_,hy,h,by rw [code_chord (ux _ hx) (uy _ hy) h,hy',neg_neg]⟩
    rwa [pow_two,show x*x = x*y by rw [h]]
  obtain ⟨t,ht'⟩ := card_pos.mp (show 0 < T.card by omega)
  have hl : T ⊆ {t,-t} := by
    intro x hx
    rw [mem_insert,mem_singleton]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp ((hq x hx).trans (hq t ht').symm)
  exact ht.not_ge ((card_le_card hl).trans card_le_two)

end Duo

end Directions
