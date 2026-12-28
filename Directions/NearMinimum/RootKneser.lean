module

public import Directions.Occupancy.RootFan
public import Directions.Occupancy.Mixed

/-!
# Kneser periods for a large subset of a circle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mobius

open scoped Pointwise

variable {A P : Finset ℂ} {p : ℂ} {n m a d h u v : ℕ}

theorem width_cores (S : Finset ℂˣ) (h : ℕ) :
    width h (coords S) = (Phase.phases h S).card := by
  rw [width,coords,image_image];rfl

theorem width_neg (S : Finset ℂ) (h : ℕ) :
    width h (S.image (-·)) ≤ width h S := by
  refine le_trans (b := ((S.image (·^h)).image ((-1:ℂ)^h * ·)).card) ?_ card_image_le
  apply card_le_card
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨_,mem_image_of_mem _ hy,by rw [←mul_pow,neg_one_mul]⟩

theorem dimensions (hu : ∀ x ∈ A, ‖x‖ = 1) (he : (codes A).card+5 < 2*A.card) :
    ∃ h : ℕ, 0 < h ∧ A.card ≤ (codes A).card ∧ A.card ≤ width h A*h ∧
      2*(width h A*h) ≤ (codes A).card + h ∧ width h (codes A)*h ≤ (codes A).card := by
  obtain ⟨S,rfl⟩ := exists_lift hu
  rw [card_coords,card_codes_units hu] at he
  have ht := Moments.no_missing (f := Units.coeHom ℂ) Units.val_injective square_bound_units he
  have hs : S.Nonempty := card_pos.mp (by omega)
  let H := (S*S).mulStabilizer
  have hh : IsFiniteSubgroup H := Phase.period_group (hs.mul hs)
  have hk : (S*H).card+(S*H).card ≤ (S*S).card + H.card := card_mul_stabilizer_add_le hs hs
  have hd : S.card ≤ (S*S).card := by
    obtain ⟨x,hx⟩ := hs
    simpa [card_translate] using (card_le_card (translate_subset_mul (B := S) hx))
  have hq : (S*S).card = width H.card (coords (S*S))*H.card := by
    rw [width_cores,←Phase.phases_card hh]
    exact congrArg Finset.card (mul_mulStabilizer_eq_self (hs.mul hs)).symm
  refine ⟨H.card,card_pos.mpr hh.nonempty,?_⟩
  rw [card_coords,card_codes_units hu,width_cores,←Phase.phases_card hh,codes_units hu,←ht]
  exact ⟨hd,card_le_card (subset_mul_left _ hh.one_mem),by omega,
    (Nat.mul_le_mul_right H.card (width_neg _ _)).trans_eq hq.symm⟩

theorem arithmetic (ha : 0 < a) (hm : m < 2*a) (hd : a ≤ d) (hd' : d ≤ m)
    (hu : a ≤ u*h) (hk : 2*(u*h) ≤ d+h) (hv : v*h ≤ d)
    (hf : a+d ≤ m + u*v*18) : (2*a-m)^2 ≤ 18*m := by
  let q := 2*a-m
  have he : q+m = 2*a := by unfold q;omega
  have hq : q ≤ h := by omega
  have h₁ : u*q ≤ a := by
    have hi : 1 ≤ u := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero (by omega : u ≤ 0),zero_mul] at hu
      omega
    have hs := Nat.mul_le_mul_right (h-q) hi
    have := Nat.mul_le_mul_left u hq
    rw [one_mul,Nat.mul_sub] at hs
    omega
  have h₂ : q*a ≤ (a+d-m)*h := by
    have h₀ : q ≤ a := by omega
    have eq : q*a+(d-a)*(m-d) = (a+d-m)*(2*a-d) := by
      zify [show a ≤ d from hd, show d ≤ m from hd',show m ≤ a+d by omega,
        show d ≤ 2*a by omega]
      have he' : (q:ℤ)+m = 2*a := by exact_mod_cast he
      linear_combination (a:ℤ)*he'
    exact (Nat.le_add_right _ _).trans (eq.le.trans (Nat.mul_le_mul_left _ (by omega)))
  have h₃ : q*a ≤ u*d*18 := by
    calc
      _ ≤ (a+d-m)*h := h₂
      _ ≤ u*v*18*h := Nat.mul_le_mul_right _ (by omega)
      _ = u*(v*h)*18 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv)
  apply Nat.le_of_mul_le_mul_right _ ha
  change q^2*a ≤ _
  calc
    _ = q*a*q := by ring
    _ ≤ u*d*18*q := Nat.mul_le_mul_right _ h₃
    _ = 18*d*(u*q) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hd') h₁

theorem off_centre_bound (hg : General P) (hs : A ⊆ P) (hu : ∀ x ∈ A, ‖x‖ = 1)
    (hp : p ∈ P) (ho : ‖p‖ ≠ 1) (hp' : p ≠ 0) (hm : (codes P).card+5 < 2*A.card) :
    (2*A.card-(codes P).card)^2 ≤ 18*(codes P).card := by
  have hl := card_le_card (codes_mono hs)
  obtain ⟨h,hh,hd,hu',hk,hv⟩ := dimensions hu (by omega)
  exact arithmetic (by omega) (by omega) hd hl hu' hk hv (fan_bound hh hp' ho hg hp hs hu)

end Mobius

end Directions
