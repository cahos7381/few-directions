module

public import Lift30.Background.Orders.Corona28Class

/-!
# Recovering the step and common order from the product alone

The largest rational-angle class of the product has cardinality h.
The rational-angle progression of the rim is already determined.
Consequently the full stack can change only by multiplication by a
2h-th root of unity. All such rotations give just two candidate stacks.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P Q D : Finset ℂ} {X Y : Finset ℝ} {h k : ℕ} {a b x y z : ℂ} {s r δ : ℝ}

theorem ruler_subset (hd : 0<δ) (hr : X = ruler r δ X.card) (hn : 0<X.card)
    (he : X+X=Y+Y) : Y⊆X := by
  have hs : Y+Y = ruler (r+r) δ (2*X.card-1) := by
    rw [←he]
    conv_lhs => rw [hr,ruler_add]
  have htop : ∀ y∈Y, y≤r := by
    intro y hy
    have hyy := add_mem_add hy hy
    rw [hs] at hyy
    obtain ⟨i,_,hi⟩ := mem_image.mp hyy
    have hpos : 0≤(i:ℝ)*δ := by positivity
    linarith
  have hr' : r∈Y := by
    have hh : r+r∈Y+Y := by
      rw [hs]
      exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
    obtain ⟨x,hx,y,hy,he'⟩ := mem_add.mp hh
    have hx' : x=r := by linarith [htop x hx,htop y hy]
    rwa [←hx']
  intro x hx
  have hxx := add_mem_add hx hx
  have hxr := add_mem_add hx hr'
  rw [hs] at hxx hxr
  obtain ⟨i,hi,hi'⟩ := mem_image.mp hxr
  obtain ⟨j,hj,hj'⟩ := mem_image.mp hxx
  have hmul : ((2*i:ℕ):ℝ)*δ = j*δ := by
    push_cast
    linarith
  have hji : 2*i=j := Nat.cast_injective (mul_right_cancel₀ hd.ne' hmul)
  have hj' := mem_range.mp hj
  rw [hr]
  exact mem_image.mpr ⟨i,mem_range.mpr (by omega),by linarith⟩

namespace Common

variable (o : Common P h)
include o

theorem product_cell_le (s : ℝ) : (cell (P*P) s).card ≤ h := by
  have ho : InOrbit (cell (P*P) s) h := by
    intro a ha b hb
    obtain ⟨ha,ha'⟩ := mem_cell.mp ha
    obtain ⟨hb,hb'⟩ := mem_cell.mp hb
    exact (o.product_iff ha hb).mpr (ha'.trans hb'.symm)
  exact ho.card o.pos (cell_unit (unit_mul o.unit o.unit) _)

theorem max_cell : ∃ s:ℝ, (cell (P*P) s).card=h := by
  obtain ⟨x,hx,_⟩ := o.least
  obtain ⟨y,hy,hn⟩ := exists_mem_ne (s:=P.image phase) o.width x
  have hs := card_le_card (cell_prod_subset o.unit y x)
  rw [o.mixed_full hy hx hn] at hs
  exact ⟨_,le_antisymm (o.product_cell_le _) hs⟩

theorem same_order (p : Common Q k) (he : P*P = Q*Q) : h=k := by
  obtain ⟨x,hx⟩ := o.max_cell
  obtain ⟨y,hy⟩ := p.max_cell
  rw [he] at hx
  rw [←he] at hy
  exact le_antisymm (hx ▸ p.product_cell_le _) (hy ▸ o.product_cell_le _)

theorem same_phases (p : Common Q k) (he : P*P=Q*Q) :
    P.image phase=Q.image phase := by
  have hs : P.image phase + P.image phase = Q.image phase + Q.image phase := by
    rw [←phase_products o.unit,←phase_products p.unit,he]
  obtain ⟨_,_,hd,hr⟩ := phase_ruler o.unit o.small
  obtain ⟨_,_,hd',hr'⟩ := phase_ruler p.unit p.small
  exact Subset.antisymm (ruler_subset hd' hr' (lt_of_lt_of_le (by decide : 0<2) p.width) hs.symm)
    (ruler_subset hd hr (lt_of_lt_of_le (by decide : 0<2) o.width) hs)

theorem same_width (p : Common Q k) (he : P*P=Q*Q) : classes P=classes Q :=
  congrArg Finset.card (o.same_phases p he)

theorem align_anchor (p : Common Q h) (he : P*P=Q*Q) (ha : a∈P) (hb : b∈Q)
    (hab : phase a=phase b) : (b/a)∈roots (2*h) := by
  have hb' : b*b∈P*P := he.symm ▸ mul_mem_mul hb hb
  have hp := (o.product_iff hb' (mul_mem_mul ha ha)).mpr
    (by rw [phase_mul (p.unit _ hb) (p.unit _ hb),phase_mul (o.unit _ ha) (o.unit _ ha),hab])
  rw [mem_roots (Nat.mul_pos (by decide : 0<2) o.pos),pow_mul,pow_two,div_mul_div_comm,div_pow,
    hp,div_self (pow_ne_zero _ (mul_ne_zero (unit_ne (o.unit _ ha)) (unit_ne (o.unit _ ha))))]

theorem align_all (p : Common Q h) (he : P*P=Q*Q) (ha : a∈P) (hb : b∈Q)
    (hab : phase a=phase b) (hx : x∈P) (hy : y∈Q) (hxy : phase x=phase y) :
    (b/a*x)^h=y^h := by
  have hb' : b*b∈P*P := he.symm ▸ mul_mem_mul hb hb
  have hy' : b*y∈P*P := he.symm ▸ mul_mem_mul hb hy
  have hp := (o.product_iff hb' (mul_mem_mul ha ha)).mpr
    (by rw [phase_mul (p.unit _ hb) (p.unit _ hb),phase_mul (o.unit _ ha) (o.unit _ ha),hab])
  have hq := (o.product_iff hy' (mul_mem_mul ha hx)).mpr
    (by rw [phase_mul (p.unit _ hb) (p.unit _ hy),phase_mul (o.unit _ ha) (o.unit _ hx),hab,hxy])
  rw [mul_pow,mul_pow] at hp hq
  have ha' := pow_ne_zero h (unit_ne (o.unit _ ha))
  have hb'' := pow_ne_zero h (unit_ne (p.unit _ hb))
  rw [mul_pow,div_pow]
  apply mul_left_cancel₀ hb''
  rw [hq,←mul_assoc,←mul_div_assoc,hp,mul_div_cancel_right₀ _ ha']

theorem same_stack (p : Common Q h) (he : P*P=Q*Q) :
    ∃ z∈roots (2*h), fill Q h = (fill P h).image (z*·) := by
  have hp := o.same_phases p he
  have hn : P.Nonempty := card_pos.mp (by have := o.small;omega)
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb,hb'⟩ := mem_image.mp (hp ▸ mem_image_of_mem phase ha : phase a∈Q.image phase)
  have hz := o.align_anchor p he ha hb hb'.symm
  have hz' := unit_ne (roots_unit (Nat.mul_pos (by decide : 0<2) o.pos) hz)
  refine ⟨_,hz,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨x,hx,hx'⟩ := (in_fill o.pos).mp hu
    obtain ⟨y,hy,hy'⟩ := mem_image.mp (hp ▸ mem_image_of_mem phase hx : phase x∈Q.image phase)
    refine (in_fill o.pos).mpr ⟨y,hy,?_⟩
    rw [←o.align_all p he ha hb hb'.symm hx hy hy'.symm,mul_pow,mul_pow,hx']
  rw [card_image_of_injective _ (mul_right_injective₀ hz'),o.completion_card,p.completion_card,
    o.same_width p he]

end Common

end Directions.Corona
