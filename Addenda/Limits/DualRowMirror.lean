module

public import Addenda.Limits.DualRowRead

/-!
# Parity forces the negative of the reflecting label
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.DoubleArc

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise

theorem opposite (hu : UnitSet S) (hs : s∈S) (hm : Even S.card)
    (hr : ∀ z∈S,s^2/z∈S) : -s∈S := by
  have hn := unit_ne (hu _ hs)
  have hi (z : ℂ) : s^2/(s^2/z)=z := div_div_cancel₀ (pow_ne_zero _ hn)
  have hh : s^2/s=s := by rw [sq,mul_div_cancel_right₀ _ hn]
  by_contra h
  have he : Even (S.erase s).card := by
    apply CompleteViews.even_paired _ (s^2/·) _ (fun x _ => hi x)
    · intro x hx hx'
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      have hx'' : s^2=x^2 := by
        rw [sq x];exact (div_eq_iff (unit_ne (hu _ hx))).mp hx'
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx'' with h'|h'
      · exact hne h'.symm
      exact h (by rw [h',neg_neg];exact hx)
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨fun h' => hne (by rw [←hi x,h',hh]),hr _ hx⟩
  have := card_erase_add_one hs
  rw [Nat.even_iff] at he hm
  omega

theorem pairing_reflect (hu : UnitSet A) (hs : s≠0) (hr : ∀ x∈A,s/x∈A) :
    ∀ z∈products A,s^2/z∈products A := by
  intro z hz
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := (mem_products hu).mp hz
  have ht : s/x≠s/y := fun h => hne (by rw [←div_div_cancel₀ (b:=x) hs,h,div_div_cancel₀ hs])
  exact (mem_products hu).mpr ⟨_,hr _ hx,_,hr _ hy,ht,by rw [div_mul_div_comm,sq]⟩

theorem Duo.mirror (o : Duo A g c q q) : ∀ x∈A,c*g^(q-1)/x∈A := by
  intro x hx
  rw [o.runs] at hx
  rcases mem_twinSet.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · rw [show c*g^(q-1)/g^i=c*g^(q-1-i) by
      rw [div_eq_iff (pow_ne_zero _ o.nz),mul_assoc,←pow_add,Nat.sub_add_cancel (by omega)]]
    exact o.second (by omega)
  rw [show c*g^(q-1)/(c*g^i)=g^(q-1-i) by
    rw [div_eq_iff (mul_ne_zero o.cnz (pow_ne_zero _ o.nz)),mul_left_comm,←pow_add,
      Nat.sub_add_cancel (by omega)]]
  exact o.first (mem_arc.mpr ⟨_,by omega,rfl⟩)

theorem Duo.negative (o : Duo A g c q q) (hm : Even (products A).card) :
    -(c*g^(q-1))∈products A := by
  have := o.len
  exact opposite (prod_unit o.unit) (o.mixed (mem_tile.mpr ⟨_,by omega,rfl⟩)) hm
    (pairing_reflect o.unit (mul_ne_zero o.cnz (pow_ne_zero _ o.nz)) o.mirror)

theorem Duo.parity (o : Duo A g c q q) (hm : Even (products A).card)
    (hN : 0<N) (ho : FitsOrder A N) : Even N := by
  have := o.len
  have hb := Rim.product_in hN (o.in_host ho hN)
  have h₁ := (mem_roots hN).mp (hb (o.negative hm))
  have h₂ : (c*g^(q-1))^N=1 :=
    (mem_roots hN).mp (hb (o.mixed (mem_tile.mpr ⟨_,by omega,rfl⟩)))
  by_contra h
  rw [(Nat.not_even_iff_odd.mp h).neg_pow,h₂] at h₁
  norm_num at h₁

end Turn.DoubleArc

end Directions
