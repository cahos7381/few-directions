module

public import Directions.Conic.PetalStability

/-!
# Product coordinates of layers and their exact cardinalities
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


theorem coord_inj (hg : g≠0) (hd : Distinct (g^h) k) (hh : 0<h)
    (hi : i<k) (hj : j<k) (hp : p∈roots h) (hq : q∈roots h)
    (he : g^i*p=g^j*q) : i=j ∧ p=q := by
  have hm := congrArg (fun z : ℂ => z^h) he
  change (g^i*p)^h=(g^j*q)^h at hm
  rw [mul_pow,mul_pow,(mem_roots hh).mp hp,(mem_roots hh).mp hq,mul_one,mul_one,
    ←pow_mul,←pow_mul,mul_comm i h,mul_comm j h,pow_mul,pow_mul] at hm
  have hij := hd.inj (pow_ne_zero h hg) hi hj hm
  subst j
  exact ⟨rfl,mul_left_cancel₀ (pow_ne_zero i hg) he⟩

theorem layers_size (hh : 0<h) (hg : g≠0) (hd : Distinct (g^h) n) (hk : k≤n) :
    (layers g h k).card=k*h := by
  let Z := fun w : ℕ × ℂ => g^w.1*w.2
  have he : layers g h k=(range k ×ˢ roots h).image Z := by
    ext z
    rw [mem_layers]
    constructor
    · rintro ⟨i,hi,u,hu,rfl⟩
      exact mem_image.mpr ⟨(i,u),mem_product.mpr ⟨mem_range.mpr hi,hu⟩,rfl⟩
    intro hz
    obtain ⟨⟨i,u⟩,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨hi,hu⟩ := mem_product.mp hw
    exact ⟨_,mem_range.mp hi,_,hu,rfl⟩
  rw [he,card_image_of_injOn,card_product,card_roots hh,card_range]
  rintro ⟨i,p⟩ hip ⟨j,q⟩ hjq he
  obtain ⟨hi,hp⟩ := mem_product.mp hip
  obtain ⟨hj,hq⟩ := mem_product.mp hjq
  obtain ⟨rfl,rfl⟩ := coord_inj hg hd hh ((mem_range.mp hi).trans_le hk)
    ((mem_range.mp hj).trans_le hk) hp hq he
  rfl

theorem layers_mul (hh : 0<h) (hk : 0<k) :
    layers g h k * layers g h k = layers g h (2*k-1) := by
  have h₁ : roots h * roots h = roots h := by
    refine Subset.antisymm ?_ (subset_mul_left _ (one_mem_roots hh))
    intro z hz
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_mul.mp hz
    exact mul_mem_roots hh hp hq
  rw [layers,mul_mul_mul_comm,arc_products hk,h₁,layers]

theorem Form.full (hs : Form P h k) (hn : P.card=k*h) (hh : 0<h) :
    ∃ (L : PlaneMap) (g : ℂ), ‖g‖=1 ∧ Distinct (g^h) (2*k) ∧ P.image L=layers g h k := by
  obtain ⟨L,g,hg,hd,hf⟩ := hs
  exact ⟨L,g,hg,hd,eq_of_subset_of_card_le hf (by
    rw [card_image_of_injective _ L.injective,hn,layers_size hh (unit_ne hg) hd (by omega)])⟩

end Turn.Petals

end Directions
