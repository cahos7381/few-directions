module

public import Lift30.Background.Rigidity.PrismAttain

/-!
# Arithmetic sharpness for the critical polygon of order 2n−2
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}

theorem run_bound (e : Border S N) (hg : IsPrimitiveRoot g N) (ht : arc g t⊆S)
    (ha : a∈absent S N) (hb : b∈absent S N) (hne : a≠b) :
    ∃ r, 0<r ∧ N=2*r*orderOf (b/a) ∧ t≤cap r (orderOf (b/a)) := by
  obtain ⟨x,hx,rfl⟩ := e.owner ha
  obtain ⟨r,d,he,f⟩ := e.normalize hx ha hb hne
  rw [←f.step.eq_orderOf]
  subst N
  exact ⟨r,f.width,rfl,f.bound hg (inv_ne_zero (unit_ne (e.unit _ hx))) (image_mono _ ht)⟩

theorem run_iff (hN : 2<N) (hg : IsPrimitiveRoot g N) (hn : 2*n=N+2)
    (hm : m+2=N) :
    Run.Has g N n m t ↔ ∃ r d, 0<r ∧ 1<d ∧ Odd d ∧ n-1=r*d ∧ t≤cap r d := by
  constructor
  · rintro ⟨S,hs,ht,hc,hv⟩
    have e : Border S N := ⟨hN,hs,by omega,by omega⟩
    obtain ⟨a,b,hne,he⟩ := card_eq_two.mp e.two
    have ha : a∈absent S N := by simp [he]
    have hb : b∈absent S N := by simp [he]
    obtain ⟨ho,hd,-⟩ := e.ratio ha hb hne
    obtain ⟨r,hr,hl,hq⟩ := run_bound e hg ht ha hb hne
    rw [mul_assoc] at hl
    exact ⟨_,_,hr,hd,ho,by omega,hq⟩
  rintro ⟨r,d,hr,hd,ho,he,hc⟩
  have hv : N=2*r*d := by rw [mul_assoc];omega
  rw [hv] at hg hm ⊢
  have f := example_pair hg hr hd ho
  have ha : arc g t⊆arc g (cap r d) := image_mono _ (range_mono hc)
  exact ⟨_,f.sub,ha.trans (attained hg hr hd ho),by rw [f.size_exact];omega,
    by have := f.border.count;omega⟩

theorem near_even (hn : 5≤n) (he : Even n) (hg : IsPrimitiveRoot g (2*n-2)) :
    Run.Has g (2*n-2) n (2*n-4) t ↔ 2*t≤n := by
  rw [run_iff (by omega) hg (by omega) (by omega)]
  constructor
  · rintro ⟨r,d,hr,hd,ho,hv,ht⟩
    have h₀ := Nat.odd_iff.mp ho
    have hl := Nat.mul_le_mul_left r (show 3≤d by omega)
    unfold cap at ht
    split at ht
    · rename_i he
      rw [he,one_mul] at hv
      omega
    omega
  intro ht
  have ho : Odd (n-1) := by rw [Nat.odd_iff];rw [Nat.even_iff] at he;omega
  exact ⟨1,n-1,by omega,by omega,ho,by simp,by simp [cap];omega⟩

theorem near_odd (hn : 5≤n) (he : Odd n) (hg : IsPrimitiveRoot g (2*n-2)) :
    Run.Has g (2*n-2) n (2*n-4) t ↔
      ∃ p, Nat.Prime p ∧ Odd p ∧ p∣n-1 ∧ t≤(n-1)/p+1 := by
  rw [run_iff (by omega) hg (by omega) (by omega)]
  have hn' := Nat.odd_iff.mp he
  constructor
  · rintro ⟨r,d,hr,hd,ho,hv,ht⟩
    have h₁ : r≠1 := by
      intro h
      rw [h,one_mul] at hv
      have := Nat.odd_iff.mp ho
      omega
    rw [cap,ite_eq_right h₁] at ht
    obtain ⟨p,hp,hl⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
    have hm : r≤(n-1)/p := (Nat.le_div_iff_mul_le hp.pos).mpr
      (by rw [hv];exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) hl))
    exact ⟨_,hp,ho.of_dvd_nat hl,hl.trans (hv.symm ▸ dvd_mul_left ..),by omega⟩
  rintro ⟨p,hp,ho,hv,ht⟩
  have hh := (Nat.div_mul_cancel hv).symm
  have hr : 0<(n-1)/p := Nat.pos_of_mul_pos_right (show 0<(n-1)/p*p by omega)
  have h₁ : (n-1)/p≠1 := by
    intro h
    rw [h,one_mul] at hh
    have := Nat.odd_iff.mp ho
    omega
  exact ⟨_,_,hr,hp.two_le,ho,hh,by rwa [cap,ite_eq_right h₁]⟩

end Turn.Rim

end Directions
