module

public import Directions.Margin.Mantle27TorusAnchorLift

/-!
# At most sixteen pairs in each second-coordinate sign
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic

variable {S : Finset (ℂ × ℂ)} {m : ℕ} {t a b c d e f D : ℂ}

theorem rectangular_slice (hm : Odd m) (ht : Sign t)
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hne : b ≠ 0 ∨ e ≠ 0)
    (hx : ∀ p ∈ S, Sign (p.1^m)) (hy : ∀ p ∈ S, p.2^m = t)
    (he : ∀ p ∈ S, (a*p.1^2+b*p.1+c)*(d*p.2^2+e*p.2+f)=D*p.1*p.2) :
    Slice S m t := by
  obtain ⟨A,_,_,_,_,_,h₁⟩ := rectangle_data ha hc hd hf hD hne
  obtain ⟨B,_,_,_,_,_,h₂⟩ := rectangle_data hd hf ha hc hD hne.symm
  refine ⟨hm,ht,hx,hy,?_,?_⟩
  · intro T hT x hv
    exact Fibre.fibre_bound (F:=A.F) x
      (fun p hp => (h₁ _ _).mpr (he p (hT hp)))
      (fun p hp => (signed_mem hm.pos (hy p (hT hp)) ht).2.2) hv
  intro T hT
  rw [← card_image_of_injective T (Equiv.prodComm ℂ ℂ).injective]
  have hf' : (T.image (Equiv.prodComm ℂ ℂ)).image Prod.fst = T.image Prod.snd := by
    rw [image_image]; rfl
  rw [← hf']
  apply fibre_pair_count (F:=B.F)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    apply (h₂ _ _).mpr
    change (d*q.2^2+e*q.2+f)*(a*q.1^2+b*q.1+c)=D*q.2*q.1
    rw [mul_comm,he q (hT hq),mul_right_comm]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact (signed_mem hm.pos rfl (hx q (hT hq))).2.2

theorem anchored_slice (hm : Odd m) (ht : Sign t)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, Sign (p.1^m)) (hy : ∀ p ∈ S, p.2^m = t)
    (he : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f)=D*p.1*p.2) :
    S.card ≤ 16 := by
  have h₀ : (-1:ℂ) ≠ 0 := by norm_num
  have h := rectangular_slice hm ht h₀ h₀ hd hf hD (.inl (by norm_num)) hx hy he
  let Q := C (-D⁻¹)*(C d*X^2+C e*X+C f)
  have hq : Q.natDegree ≤ 2 := by unfold Q;compute_degree
  have hr (p) (hp : p ∈ S) : P p.1 * Q.eval p.2 = p.2 := by
    have hn := (signed_mem hm.pos rfl (hx p hp)).2.2
    apply mul_left_cancel₀ (mul_ne_zero hD hn)
    simp only [Q,eval_mul,eval_C,eval_add,eval_X,eval_pow]
    rw [mul_assoc D p.1,← mul_assoc p.1 (P p.1),P_times hn]
    field_simp
    linear_combination he p hp
  obtain ⟨A⟩ := anchor_lift h hq hr
  apply A.sixteen h
  intro s hs hs'
  have hu (a : ℂ) (hs : Sign a) : a^m*a = 1 := by
    rcases hs with rfl|rfl
    · rw [one_pow,mul_one]
    rw [hm.neg_one_pow]
    norm_num
  have hsc : Scaled S Prod.fst Prod.snd m s t := by
    intro p hp
    rw [Directions.mem_roots hm.pos,Directions.mem_roots hm.pos,mul_pow,mul_pow,
      hs' p hp,hy p hp,hu s hs,hu t ht]
    exact ⟨rfl,rfl⟩
  exact (torsion_twin_odd_scaled hm.pos hm hs.ne ht.ne hd hf hD hsc he).trans (by
    split <;> decide)

end Dyadic

end Directions.Biquad
