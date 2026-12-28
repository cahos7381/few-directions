module

public import Directions.Margin.Trace27ChordRatio
public import Directions.Conic.PetalDensity

/-!
# Quotients from dense subsets of rotated polygons

Losing fewer than half a layer preserves all quotients of any number
of consecutive layers. No pair needs to be discarded for being diagonal.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical Pointwise ComplexConjugate

namespace Directions.Chord

open Turn Turn.Petals

variable {P : Finset ℂ} {h k n i j l : ℕ} {g x y : ℂ}

private theorem shift_div (hg : g ≠ 0) (he : k - 1 + i = l + j) (x y : ℂ) :
    g^(k-1) * ((g^i*x)/(g^j*y)) = g^l * (x/y) := by
  rw [←mul_div_assoc,←mul_assoc,←pow_add,he,pow_add]
  rw [mul_right_comm (g^l) (g^j),mul_comm _ (g^j),mul_div_mul_left _ _ (pow_ne_zero _ hg),
    mul_div_assoc]

private theorem common_root {V : Finset ℂ} {Z W : ℂ → ℂ}
    (hh : 0 < h) (hs : P ⊆ V) (hr : 2*(V.card-P.card)<h)
    (hz : Function.Injective Z) (hw : Function.Injective W)
    (hZ : ∀ u ∈ roots h, Z u ∈ V) (hW : ∀ u ∈ roots h, W u ∈ V) :
    ∃ u ∈ roots h, Z u ∈ P ∧ W u ∈ P := by
  have hc : V.card = P.card + (V.card-P.card) := by
    have := card_le_card hs
    omega
  have h₁ := move_few hz.injOn hZ hs hc
  have h₂ := move_few hw.injOn hW hs hc
  by_contra! he
  have ht : roots h ⊆ ((roots h).filter (fun u => Z u ∉ P)) ∪
      ((roots h).filter (fun u => W u ∉ P)) := by
    intro u hu
    by_cases ha : Z u ∈ P
    · exact mem_union_right _ (mem_filter.mpr ⟨hu, he u hu ha⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hu,ha⟩)
  have := (card_le_card ht).trans ((card_union_le ..).trans (Nat.add_le_add h₁ h₂))
  rw [card_roots hh] at this
  omega

theorem shifted_layer_quotients (hh : 0 < h) (hk : 0 < k) (hg : g ≠ 0)
    (hs : P ⊆ layers g h k) (hr : 2*((layers g h k).card-P.card)<h) :
    (P/P).image (g^(k-1) * ·) = layers g h (2*k-1) := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hw
    obtain ⟨i,hi,u,hu,hx₀⟩ := mem_layers.mp (hs hx)
    obtain ⟨j,hj,v,hv,hy₀⟩ := mem_layers.mp (hs hy)
    subst x y
    let l := k - 1 + i - j
    refine mem_layers.mpr ⟨l,by unfold l; omega,u/v,?_,?_⟩
    · rw [div_eq_mul_inv]
      exact mul_mem_roots hh hu (inv_mem_roots hh hv)
    exact (shift_div (k:=k) (i:=i) (j:=j) (l:=l) hg (by unfold l; omega) u v).symm
  intro z hz
  obtain ⟨l,hl,u,hu,rfl⟩ := mem_layers.mp hz
  let i := l - (k-1)
  let j := k - 1 - l
  have hi : i < k := by unfold i; omega
  have hj : j < k := by unfold j; omega
  have he : k - 1 + i = l + j := by unfold i j; omega
  obtain ⟨v,hv,hx,hy⟩ := common_root (Z:=fun v => g^i*(u*v)) (W:=fun v => g^j*v)
    hh hs hr
    ((mul_right_injective₀ (pow_ne_zero i hg)).comp
      (mul_right_injective₀ (unit_ne (roots_unit hh hu))))
    (mul_right_injective₀ (pow_ne_zero j hg))
    (fun v hv => mem_layers.mpr ⟨i,hi,_,mul_mem_roots hh hu hv,rfl⟩)
    (fun v hv => mem_layers.mpr ⟨j,hj,v,hv,rfl⟩)
  refine mem_image.mpr ⟨_,mem_div.mpr ⟨_,hx,_,hy,rfl⟩,?_⟩
  rw [shift_div hg he,mul_div_cancel_right₀ _ (unit_ne (roots_unit hh hv))]

theorem lengths_dense_layers (hh : 0 < h) (hk : 0 < k) (hg : ‖g‖ = 1)
    (hd : Shapes.Distinct (g^h) n) (hn : 2*k-1 ≤ n)
    (hs : P ⊆ layers g h k) (hr : 2*(k*h-P.card)<h) :
    (lengths P).card = (2*k-1)*h / 2 := by
  have ht : 2*((layers g h k).card-P.card)<h := by
    rw [layers_size hh (unit_ne hg) hd (by omega)]
    exact hr
  have hc := congrArg Finset.card (shifted_layer_quotients hh hk (unit_ne hg) hs ht)
  rw [card_image_of_injective _ (mul_right_injective₀ (pow_ne_zero _ (unit_ne hg))),
      layers_size hh (unit_ne hg) hd hn] at hc
  rw [lengths_of_unit (fun z hz => layers_unit hh hg z (hs hz)),hc]

end Directions.Chord
