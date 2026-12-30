module

public import Addenda.Configurations.Bands28Mobius

/-!
# Overlaps of translated supports and a small ambient polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}

variable {W H : Finset ℂ} {p q i j : ℕ}

def retain (T : Finset ℂ) (c : ℂ) := T.filter fun t => c*t∈T

def SmallLoss (T : Finset ℂ) (r : ℕ) : Prop :=
  ∀ c∈T/T, T.card≤(retain T c).card+2*r

theorem retain_at : z∈retain T c ↔ z∈T ∧ c*z∈T := mem_filter

theorem intersection_lb (hs : S⊆W) (ht : T⊆W) :
    S.card+T.card≤(S∩T).card+W.card := by
  have := card_le_card (union_subset hs ht)
  have := card_union_add_card_inter S T
  omega

theorem retain_mul (hb : b≠0) :
    (retain T a).card+(retain T b).card ≤ (retain T (a*b)).card+T.card := by
  have hs : shift b (retain T b) ⊆ T := image_subset_iff.mpr fun _ hx => (retain_at.mp hx).2
  have ht := intersection_lb hs (show retain T a⊆T from filter_subset ..)
  rw [shift_size hb,add_comm _ (retain T a).card] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  have hw : shift b (retain T b) ∩ retain T a ⊆ shift b (retain T (a*b)) := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
    obtain ⟨t,ht,rfl⟩ := mem_shift.mp h₁
    exact mem_shift.mpr ⟨t,retain_at.mpr
      ⟨(retain_at.mp ht).1,by rw [mul_assoc];exact (retain_at.mp h₂).2⟩,rfl⟩
  simpa only [shift_size hb] using card_le_card hw

theorem retain_pairs (hu : UnitSet T) :
    ∑ c∈T/T, (retain T c).card ≤ T.card*T.card := by
  let D := ((T/T) ×ˢ T).filter fun z => z.1*z.2∈T
  have hc : D.card=∑ c∈T/T, (retain T c).card := by
    trans ∑ z∈(T/T) ×ˢ T, if z.1*z.2∈T then (1:ℕ) else 0
    · rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
    rw [sum_product]
    exact sum_congr rfl fun x _ => by rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
  rw [←hc,←card_product]
  refine card_le_card_of_injOn (fun z : ℂ × ℂ => (z.1*z.2,z.2)) (fun z hz =>
    mem_product.mpr ⟨(mem_filter.mp hz).2,(mem_product.mp (mem_filter.mp hz).1).2⟩) ?_
  rintro ⟨x,y⟩ hy ⟨u,v⟩ hv he
  obtain ⟨he',rfl⟩ := Prod.mk.inj he
  exact Prod.ext (mul_right_cancel₀ (unit_ne (hu _ (mem_product.mp
    (mem_filter.mp hy).1).2)) he') rfl

theorem ratio_unit (hu : UnitSet T) : UnitSet (T/T) := by
  intro c hc
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hc
  rw [norm_div,hu _ hx,hu _ hy,div_one]

theorem short_loss (hs : Solution X T)
    (hi : ∀ x∈X, ∀ y∈X, T.card≤(retain T (y/x)).card+r) :
    SmallLoss T r := by
  intro c hc
  obtain ⟨u,hu',v,hv,rfl⟩ := mem_div.mp hc
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp (hs.labels.symm.subset hu')
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_mul.mp (hs.labels.symm.subset hv)
  have hn := div_ne_zero (unit_ne (hs.unit _ hy)) (unit_ne (hs.unit _ hq))
  have := retain_mul (T:=T) (a:=x/p) hn
  have := hi p hp x hx
  have := hi q hq y hy
  rw [mul_div_mul_comm]
  omega

theorem small_roots (hu : UnitSet T) (hs : SmallLoss T r) (hr : 4*r<T.card) :
    T/T=roots (T/T).card := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<T.card by omega)
  have hu' := ratio_unit hu
  obtain ⟨A,ha⟩ := exists_lift hu'
  have hv {x : ℂ} (hx : x∈T/T) : x⁻¹∈T/T := by
    obtain ⟨y,hy,u,hu,rfl⟩ := mem_div.mp hx
    rw [inv_div];exact div_mem_div hu hy
  have hg : IsFiniteSubgroup A := by
    constructor
    · rw [←mem_coords,ha,Units.val_one]
      exact mem_div.mpr ⟨_,hz,_,hz,div_self (unit_ne (hu _ hz))⟩
    · intro x y hx hy
      rw [←mem_coords,ha] at hx hy ⊢
      have h₁ := hs _ hx
      have h₂ := hs _ hy
      have h₃ := retain_mul (T:=T) (a:=(x:ℂ)) y.ne_zero
      obtain ⟨t,ht⟩ := card_pos.mp (show 0<(retain T ((x:ℂ)*(y:ℂ))).card by omega)
      obtain ⟨ht,ht'⟩ := retain_at.mp ht
      exact mem_div.mpr ⟨_,ht',_,ht,mul_div_cancel_right₀ _ (unit_ne (hu _ ht))⟩
    intro x hx
    rw [←mem_coords,ha] at hx ⊢
    simpa using hv hx
  rw [←ha,card_coords,hg.coords_eq_roots]

theorem small_size (hu : UnitSet T) (hs : SmallLoss T r) (hr : 4*r<T.card) :
    (T/T).card≤T.card+4*r := by
  have he : (T/T).card*(T.card-2*r) ≤ T.card*T.card := by
    rw [←smul_eq_mul,←sum_const]
    exact (sum_le_sum (fun c hc => Nat.sub_le_iff_le_add.mpr (hs c hc))).trans (retain_pairs hu)
  have hh : T.card*T.card≤(T.card+4*r)*(T.card-2*r) := by
    have := Nat.mul_le_mul_left (2*r) hr.le
    rw [Nat.mul_sub,Nat.add_mul,Nat.add_mul]
    apply Nat.le_sub_of_add_le
    nlinarith
  exact Nat.le_of_mul_le_mul_right (he.trans hh) (by omega)

end Bands
end Directions
