module

public import Directions.Occupancy.RootBound

/-!
# Shared directions between any input layers and any output layers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mobius

open Chord

variable {h : ℕ} {S A P : Finset ℂ} {p : ℂ}

theorem block (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hu : ∀ x ∈ S, ‖x‖ = 1) (hx : ∀ x ∈ S, ∀ y ∈ S, x^h = y^h)
    (hf : ∀ x ∈ S, ∀ y ∈ S, (fan p x)^h = (fan p y)^h) :
    S.card ≤ 18 := by
  rcases S.eq_empty_or_nonempty with rfl|⟨u,hU⟩
  · simp
  let v := partner p u
  have hu' := unit_ne (hu u hU)
  have hv : v ≠ 0 := by
    intro he
    have h : p + u*v*conj p = u+v := through_partner (hu u hU) ho
    simp [he] at h
    exact ho (h.symm ▸ hu u hU)
  have g : Graph S h (fun x => x/u) (fun x => partner p x/v) (p/u) (v*conj p) (v/u) := by
    refine ⟨fun _ _ _ _ he => (div_left_inj₀ hu').mp he,?_,?_,?_,
      mul_ne_zero hv (by simpa using hp),div_ne_zero hv hu',?_⟩
    · intro x hx'
      rw [mem_roots hh,div_pow,hx x hx' u hU,div_self (pow_ne_zero _ hu')]
    · intro x hx'
      have ht : (partner p x)^h = v^h := by
        unfold v partner
        rw [div_pow,div_pow,neg_eq_neg_one_mul (fan p x),neg_eq_neg_one_mul (fan p u),
          mul_pow,mul_pow,hx x hx' u hU,hf x hx' u hU]
      rw [mem_roots hh,div_pow,ht,div_self (pow_ne_zero _ hv)]
    · intro x hx'
      field_simp
      have h := through_partner (hu x hx') ho
      unfold Through at h
      linear_combination h
    · intro e
      apply Polar.off ho
      field_simp at e
      exact e
  exact g.all hh

def width (h : ℕ) (A : Finset ℂ) := (A.image (·^h)).card

theorem fan_bound (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hg : General P) (hp' : p ∈ P)
    (ha : A ⊆ P) (hu : ∀ x ∈ A, ‖x‖ = 1) :
    A.card + (codes A).card ≤ (codes P).card + width h A * width h (codes A) * 18 := by
  obtain ⟨T,hT,hc,hf⟩ := hg.fan_overlap hp' ha (fun h => ho (hu _ h))
  let I := A.image (·^h) ×ˢ (codes A).image (·^h)
  let f := fun x : ℂ => (x^h,(fan p x)^h)
  have ht : Set.MapsTo f ↑T ↑I := fun _ hx =>
    mem_product.mpr ⟨mem_image_of_mem _ (hT hx),mem_image_of_mem _ (hf _ hx)⟩
  have hn : T.card ≤ I.card * 18 := by
    rw [card_eq_sum_card_fiberwise ht,←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i _
    refine block hh hp ho (fun x hx => hu x (hT (mem_filter.mp hx).1)) ?_ ?_
    · exact fun x hx y hy => congrArg Prod.fst
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    exact fun x hx y hy => congrArg Prod.snd
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  rw [show I.card = width h A * width h (codes A) from card_product ..] at hn
  omega

end Mobius

end Directions
