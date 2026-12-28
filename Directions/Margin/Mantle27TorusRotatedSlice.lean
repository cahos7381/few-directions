module

public import Directions.Margin.Mantle27TorusRotatedLift

/-!
# The sixteen-point per-sign bound for every cyclotomic phase
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

open IntermediateField

namespace Dyadic

variable {S : Finset (ℂ × ℂ)} {m : ℕ} {t u v d e f D : ℂ}

theorem odd_shifted (hm : Odd m) {s : ℂ} (hs : Sign s) (ht : Sign t)
    (hu : u ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1^m = s) (hy : ∀ p ∈ S, p.2^m = t)
    (he : ∀ p ∈ S, ((-u)*p.1^2+2*p.1+(-u⁻¹))*(d*p.2^2+e*p.2+f)=D*p.1*p.2) :
    S.card ≤ 16 := by
  have hpow (a : ℂ) (hs : Sign a) : a^m*a = 1 := by
    rcases hs with rfl|rfl
    · rw [one_pow,mul_one]
    rw [hm.neg_one_pow]
    norm_num
  let g (p : ℂ × ℂ) := (u*p.1,p.2)
  have hi : Function.Injective g := by
    intro p q h
    obtain ⟨hf',hs⟩ := Prod.mk.inj h
    exact Prod.ext (mul_left_cancel₀ hu hf') hs
  have hsc : Scaled (S.image g) Prod.fst Prod.snd m (s/u) t := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    simp only [g,← mul_assoc (s/u) u,div_mul_cancel₀ _ hu]
    rw [Directions.mem_roots hm.pos,Directions.mem_roots hm.pos,mul_pow,mul_pow,
      hx q hq,hy q hq,hpow s hs,hpow t ht]
    exact ⟨rfl,rfl⟩
  rw [← card_image_of_injective S hi]
  apply le_trans _ (show (if s/u=1 then 12 else 16) ≤ 16 by split <;> decide)
  apply torsion_twin_odd_scaled hm.pos hm (div_ne_zero hs.ne hu) ht.ne hd hf hD hsc (e:=e)
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  simp only [g]
  linear_combination u*he q hq+(d*q.2^2+e*q.2+f)*(mul_inv_cancel₀ hu)

theorem rotated_slice (hm : Odd m) (ht : Sign t)
    (hu : u ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hz : u ∈ ℚ⟮Directions.Apex.edge (2*m)⟯)
    (hx : ∀ p ∈ S, Sign (p.1^m)) (hy : ∀ p ∈ S, p.2^m = t)
    (he : ∀ p ∈ S, ((-u)*p.1^2+2*p.1+(-u⁻¹))*(d*p.2^2+e*p.2+f)=D*p.1*p.2) :
    S.card ≤ 16 := by
  have h := rectangular_slice hm ht (neg_ne_zero.mpr hu)
    (neg_ne_zero.mpr (inv_ne_zero hu)) hd hf hD (.inl (by norm_num)) hx hy he
  obtain ⟨F⟩ := Frobenius.exists_frob hm
  obtain ⟨M⟩ := Place.exists_place
  obtain ⟨b,hb,hb',ha,hn⟩ := normalize F M hz
  let Q := C (-(u*D*b^2)⁻¹)*(C d*X^2+C e*X+C f)
  have hq : Q.natDegree ≤ 2 := by unfold Q;compute_degree
  have hr (p) (hp : p ∈ S) : (b*u*p.1-b)^2 * Q.eval p.2 = p.1*p.2 := by
    simp only [Q,eval_mul,eval_C,eval_add,eval_X,eval_pow]
    field_simp
    linear_combination u*he p hp+(d*p.2^2+e*p.2+f)*(mul_inv_cancel₀ hu)
  obtain ⟨A⟩ := weight_lift F M h ha hb hn hq hr
  exact A.sixteen h (fun _ hs hs' => odd_shifted hm hs ht hu hd hf hD hs' hy he)

end Dyadic

end Directions.Biquad
