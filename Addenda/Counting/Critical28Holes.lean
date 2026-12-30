module

public import Addenda.Counting.Critical28Scale

/-!
# The least common orbit of the missing products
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


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

variable {D : Finset ℂ} {g : ℕ}

/-- The difference group of the holes. -/
structure Span (D : Finset ℂ) (h : ℕ) : Prop where
  pos : 0<h
  orbit : InOrbit D h
  least : ∀ j:ℕ, 0<j → InOrbit D j → h≤j

theorem common_span (hd : InOrbit D h) (hh : 0<h) : ∃ j, Span D j := by
  let f (i : ℕ) := 0 < i ∧ InOrbit D i
  have hf : ∃ i, f i := ⟨_,hh,hd⟩
  exact ⟨Nat.find hf,(Nat.find_spec hf).1,(Nat.find_spec hf).2,fun _ hi ho =>
    Nat.find_min' hf ⟨hi,ho⟩⟩

theorem Span.divides (s : Span D h) (hu : UnitSet D) (hp : InOrbit D q) : h∣q := by
  have he : InOrbit D (Nat.gcd h q) := by
    intro x hx y hy
    have hn := unit_ne (hu _ hy)
    have hf (j : ℕ) : (x/y)^j=1 ↔ x^j=y^j := by
      rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hn)]
    rw [←hf,pow_gcd_eq_one,hf,hf]
    exact ⟨s.orbit _ hx _ hy,hp _ hx _ hy⟩
  exact Nat.gcd_eq_left_iff_dvd.mp (le_antisymm
    (Nat.le_of_dvd s.pos (Nat.gcd_dvd_left ..)) (s.least _ (Nat.gcd_pos_of_pos_left q s.pos) he))

theorem Span.many (s : Span D h) (hd : 2≤D.card) : 2≤h := by
  by_contra! hl
  have hp := s.pos
  have hw : D.card≤1 := card_le_one.mpr fun x hx y hy => by
    have he := s.orbit x hx y hy
    rwa [show h=1 by omega,pow_one,pow_one] at he
  omega

/-- If two occupied classes face the missing orbit, they leave at least
half as many empty positions as there are missing products. -/
theorem Span.vacant (s : Span D h) (hd : UnitSet D)
    (hu : UnitSet A) (hv : UnitSet B) (ha : A.Nonempty) (hb : B.Nonempty) (hd' : D.Nonempty)
    (hs : Disjoint D (A*B)) (he : ∀ x∈A, ∀ y∈B, ∀ z∈D, (x*y)^h=z^h) :
    2*(A.card+B.card)+D.card≤2*h := by
  have hsub : InOrbit (A∪D*B⁻¹) h := by
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    obtain ⟨z,hz⟩ := hd'
    have ht (w : ℂ) (hw : w∈A∪D*B⁻¹) : w^h=x^h := by
      rcases mem_union.mp hw with hw|hw
      · have hp := (he _ hw _ hy _ hz).trans (he _ hx _ hy _ hz).symm
        rw [mul_pow,mul_pow] at hp
        exact mul_right_cancel₀ (pow_ne_zero _ (unit_ne (hv _ hy))) hp
      obtain ⟨u,hu',v,hv',rfl⟩ := mem_mul.mp hw
      obtain ⟨w,hw',rfl⟩ := mem_inv.mp hv'
      rw [mul_pow,←he _ hx _ hw' _ hu',mul_pow,inv_pow,
        mul_inv_cancel_right₀ (pow_ne_zero _ (unit_ne (hv _ hw')))]
    exact fun _ hw _ hw' => (ht _ hw).trans (ht _ hw').symm
  have hi : UnitSet B⁻¹ := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_inv.mp hx
    rw [norm_inv,hv _ hy,inv_one]
  have hw : UnitSet (A∪D*B⁻¹) := by
    intro x hx
    exact (mem_union.mp hx).elim (hu _) ((hd.prod hi) _)
  have hn : Disjoint A (D*B⁻¹) := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨z,hz,u,hv',rfl⟩ := mem_mul.mp hx'
    obtain ⟨y,hy,rfl⟩ := mem_inv.mp hv'
    have hu' := mul_mem_mul hx hy
    rw [inv_mul_cancel_right₀ (unit_ne (hv _ hy))] at hu'
    exact disjoint_left.mp hs hz hu'
  have hc := hsub.card s.pos hw
  rw [card_union_of_disjoint hn] at hc
  by_contra! hl
  obtain ⟨j,hj,hj',ho⟩ := Corona.mixed hd hi hd' hb.inv
    (by rw [card_inv];omega)
  have := s.least j ((card_pos.mpr hd').trans_le hj) ho
  have := card_pos.mpr ha
  omega

end Critical

end Bands
end Directions
