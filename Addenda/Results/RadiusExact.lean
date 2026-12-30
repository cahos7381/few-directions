module

public import Addenda.Results.RadiusContact

/-!
# One or two common directions over all roots of unity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Radius

open Conductor Directions.Torsion
open scoped Classical

variable {x y z u v w a b c p q r s : ℂ} {n h l k : ℕ} {j : ℚ}

def torsion (x : ℂ) := ∃ m : ℕ, 0 < m ∧ x^m = 1

theorem torsion.norm (hx : torsion x) : ‖x‖ = 1 := by
  obtain ⟨h,hh,hx⟩ := hx
  exact pow_unit hh hx

theorem High.flat (H : High z l) (hz : ‖z‖ = 1) (hx : ‖x‖ = 1) :
    code (x+1+z) = 1 ↔ x = -z ∨ x = conj z := by
  rw [code,div_eq_one_iff_eq (by simpa only [map_ne_zero] using H.nonzero hz hx),
    map_add,map_add,map_one]
  constructor
  · intro he
    have hi : (x+z)*(x-conj z) = 0 := by
      linear_combination x*he + unit_conj hx - unit_conj hz
    simpa only [mul_eq_zero,add_eq_zero_iff_eq_neg,sub_eq_zero] using hi
  rintro (rfl|rfl)
  · rw [map_neg];ring
  rw [starRingEnd_self_apply]
  ring

theorem double_shift {r : ℚ} (h : (j = r ∧ y = z) ∨ (j = -r ∧ y = -z)) :
    code (z+r) = code (y+j) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  rw [Rat.cast_neg,←neg_add,code_neg]

theorem High.contact (H : High z l) (J : Regular j)
    (hx : torsion x) (hz : torsion z) (hy : torsion y) :
    code (x+1+z) = code (y+j) ↔
    ((x = -z ∨ x = conj z) ∧ Sign y) ∨
    (x = 1 ∧ ((j = 2 ∧ y = z) ∨ (j = -2 ∧ y = -z))) ∨
    (x = z ∧ ((j = 1/2 ∧ y = z) ∨ (j = -(1/2) ∧ y = -z))) := by
  have ht (h : Sign y) : code (y+j) = 1 := by
    simpa only [fan,sub_neg_eq_add] using on_axis (Regular.real j) J.out h
  constructor
  · intro he
    rcases H.cut J hx hz hy he with rfl|rfl|hr
    · rw [first_code] at he
      exact .inr (.inl ⟨rfl,rational_inject H twice J hz hy he⟩)
    · rw [last_code] at he
      exact .inr (.inr ⟨rfl,rational_inject H half J hz hy he⟩)
    have hs := sign_of_real hy.norm hr
    exact .inl ⟨(H.flat hz.norm hx.norm).mp (he.trans (ht hs)),hs⟩
  rintro (⟨h,hs⟩|⟨e,h⟩|⟨e,h⟩)
  · exact ((H.flat hz.norm hx.norm).mpr h).trans (ht hs).symm
  · rw [e,first_code];exact double_shift h
  rw [e,last_code];exact double_shift h


theorem High.nonreal (H : High z l) (hz : ‖z‖ = 1) : conj z ≠ z :=
  fun e => H.ne (show 0 < 2 by decide) (by decide) (even_pow hz e (dvd_refl 2))

theorem High.second_ray (H : High z l) (hz : ‖z‖ = 1) (J : Regular j) :
    ray (z+j) ≠ ray 1 := by
  intro he
  have hv := (ray_eq_iff (J.nz hz) one_ne_zero).mp he
  rw [show code 1 = 1 by simp [code]] at hv
  exact mark_ne_one (H.nonreal hz) (Regular.real j) (by rw [fan,sub_neg_eq_add];exact hv)

theorem torsion.neg (hz : torsion z) : torsion (-z) := by
  obtain ⟨n,hn,hz⟩ := hz
  exact ⟨2*n,by omega,by rw [pow_mul,neg_sq,pow_right_comm,hz,one_pow]⟩

theorem torsion.one : torsion 1 := ⟨1,by decide,one_pow _⟩

theorem High.mem (H : High z l) (hz : torsion z) (J : Regular j) {L : Submodule ℝ ℂ} :
    L ∈ wheel 1 (-(1+z)) ∩ wheel 1 (-j) ↔
      L = ray 1 ∨ ((j = 2 ∨ j = -2) ∧ L = ray (1+1+z)) ∨
      ((j = 1/2 ∨ j = -(1/2)) ∧ L = ray (z+1+z)) := by
  simp only [Set.mem_inter_iff,wheel,Set.mem_ofPred_eq,one_mul,sub_neg_eq_add,←add_assoc]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
    change torsion x at hx
    change torsion y at hy
    have ht := (H.contact J hx hz hy).mp
      ((ray_eq_iff (H.nonzero hz.norm hx.norm) (J.nz hy.norm)).mp he)
    rcases ht with ⟨hf,_⟩|⟨rfl,hr⟩|⟨e,hr⟩
    · exact .inl ((ray_eq_iff (H.nonzero hz.norm hx.norm) one_ne_zero).mpr (by
        rw [(H.flat hz.norm hx.norm).mpr hf];simp [code]))
    · exact .inr (.inl ⟨hr.imp And.left And.left,rfl⟩)
    exact .inr (.inr ⟨hr.imp And.left And.left,by rw [e]⟩)
  have hf (x y : ℂ) (hx : torsion x) (hy : torsion y) (he : L = ray (x+1+z))
      (ht : code (x+1+z) = code (y+j)) :
      (∃ x, torsion x ∧ L = ray (x+1+z)) ∧ (∃ y, torsion y ∧ L = ray (y+j)) :=
    ⟨⟨x,hx,he⟩,⟨y,hy,he.trans ((ray_eq_iff (H.nonzero hz.norm hx.norm) (J.nz hy.norm)).mpr ht)⟩⟩
  rintro (he|⟨h|h,he⟩|⟨h|h,he⟩)
  · apply hf _ _ hz.neg torsion.one
    · rw [he,show -z+1+z = 1 by ring]
    exact (H.contact J hz.neg hz torsion.one).mpr (.inl ⟨.inl rfl,.inl rfl⟩)
  · exact hf _ _ torsion.one hz he ((H.contact J torsion.one hz hz).mpr
      (.inr (.inl ⟨rfl,.inl ⟨h,rfl⟩⟩)))
  · exact hf _ _ torsion.one hz.neg he ((H.contact J torsion.one hz hz.neg).mpr
      (.inr (.inl ⟨rfl,.inr ⟨h,rfl⟩⟩)))
  · exact hf _ _ hz hz he ((H.contact J hz hz hz).mpr (.inr (.inr ⟨rfl,.inl ⟨h,rfl⟩⟩)))
  exact hf _ _ hz hz.neg he ((H.contact J hz hz hz.neg).mpr (.inr (.inr ⟨rfl,.inr ⟨h,rfl⟩⟩)))

end Radius

end Directions
