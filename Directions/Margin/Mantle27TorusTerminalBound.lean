module

public import Directions.Margin.Mantle27TorusTwoTests

/-!
# An even middle coefficient improves the terminal count to twenty-eight
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad
variable (Q : Quad) {m : ℕ} {a b c v : ℂ} {S : Finset (ℂ × ℂ)}

theorem even_bound (hm : Odd m) (hi : Q.Integral) (hh : Q.e/2 ∈ O)
    (hx : ∀ p ∈ S, Sign (p.1^m)) (hy : ∀ p ∈ S, Sign (p.2^m))
    (he : ∀ p ∈ S, Q.Holds p.1 p.2) :
    S.card ≤ 28 := by
  obtain ⟨a,b,c,h⟩ := Q.quartic hm hx hy he
  let U := S.filter (fun p => p.2^m=1)
  let V := S.filter (fun p => ¬p.2^m=1)
  have hu (p) (hp : p ∈ U) : p.2^m=1 := (mem_filter.mp hp).2
  have hv (p) (hp : p ∈ V) : p.2^m = -1 :=
    (hy p (mem_filter.mp hp).1).resolve_left (mem_filter.mp hp).2
  have side {T : Finset (ℂ × ℂ)} {t : ℂ} (ht : Sign t)
      (hs : T ⊆ S) (hy : ∀ p ∈ T, p.2^m=t) : T.card ≤ 16 :=
    anchored_slice hm ht Q.hd Q.hf (by norm_num : (-1:ℂ) ≠ 0)
      (fun p hp => hx p (hs hp)) hy (fun p hp =>
        (Q.rect (signed_mem hm.pos rfl (hx p (hs hp))).2.2).mp (he p (hs hp)))
  have h₁ : U.card ≤ 16 := side (.inl rfl) (filter_subset ..) hu
  have h₂ : V.card ≤ 16 := side (.inr rfl) (filter_subset ..) hv
  have hcard : U.card+V.card=S.card :=
    card_filter_add_card_filter_not (s:=S) (fun p => p.2^m=1)
  by_contra! hc
  obtain ⟨h₃,h₄⟩ := Q.large_side (S:=U) hm (.inl rfl) hi hh (fun p hp => hx p (mem_filter.mp hp).1)
    hu (a:=a) (b:=b) (c:=c) (fun p hp => h p (mem_filter.mp hp).1) (by omega)
  have h₅ := (Q.large_side (S:=V) hm (.inr rfl) hi hh (fun p hp => hx p (mem_filter.mp hp).1)
    hv (a:=a) (b:=b) (c:=c) (fun p hp => h p (mem_filter.mp hp).1) (by omega)).2
  have ht := Q.no_two_tests (S:=U) hm hi h₃ hu (fun p hp => he p (mem_filter.mp hp).1) h₄ h₅
  omega

theorem shift_eval (hv : v ≠ 0) (y : ℂ) :
    (Q.shift v hv).poly.eval (v*y) = v*Q.poly.eval y := by
  rw [poly_eval,poly_eval]
  simp only [shift]
  field_simp

theorem terminal_bound (hm : Odd m) (hv : v ≠ 0) (hu : v ∈ O)
    (hs : Scaled S Prod.fst Prod.snd (2*m) 1 v)
    (hy : ∀ p ∈ S, p.2 ∈ O)
    (he : ∀ p ∈ S, Q.Holds p.1 p.2) (hc : 16 < S.card) :
    Q.Integral ∧ S.card ≤ 32 ∧ (Q.e/2 ∈ O → S.card ≤ 28) := by
  let g (p : ℂ × ℂ) := (p.1,v*p.2)
  have hi : Function.Injective g := by
    intro p q h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (mul_left_cancel₀ hv h₂)
  let T := S.image g
  have hcard : T.card=S.card := card_image_of_injective S hi
  have ht (p) (hp : p ∈ T) : p.1 ∈ Directions.roots (2*m) ∧
      p.2 ∈ Directions.roots (2*m) ∧ (Q.shift v hv).Holds p.1 p.2 := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have h := hs q hq
    rw [one_mul] at h
    exact ⟨h.1,h.2,(Q.shift_iff hv).mpr (he q hq)⟩
  have hq : (Q.shift v hv).Integral := fun _ hz =>
    (Q.shift v hv).all_integral hm (fun p hp => (ht p hp).1) (fun p hp => (ht p hp).2.1)
      (fun p hp => (ht p hp).2.2) (by omega) hz
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by omega)
  have hy' := signed_mem hm.pos rfl (Polar.half_sign hm.pos (hs p hp).2)
  have hv' : v⁻¹ ∈ O := by
    have h := O.mul_mem hy'.2.1 (hy p hp)
    rwa [mul_inv,mul_assoc,inv_mul_cancel₀ (right_ne_zero_of_mul hy'.2.2),mul_one] at h
  refine ⟨?_,?_,?_⟩
  · intro z hz
    have h := O.mul_mem hv' (hq _ (O.mul_mem hu hz))
    rwa [shift_eval,inv_mul_cancel_left₀ hv] at h
  · apply torsion_twin_twice_scaled hm hv Q.hd Q.hf (by norm_num : (-1:ℂ) ≠ 0) hs
    intro q hq'
    have hn := right_ne_zero_of_mul (unit_ne (roots_unit (by have := hm.pos;omega) (hs q hq').1))
    exact (Q.rect hn).mp (he q hq')
  intro hh
  rw [← hcard]
  apply (Q.shift v hv).even_bound hm hq hh
  · exact fun p hp => Polar.half_sign hm.pos (ht p hp).1
  · exact fun p hp => Polar.half_sign hm.pos (ht p hp).2.1
  exact fun p hp => (ht p hp).2.2

end Dyadic.Quad

end Directions.Biquad
