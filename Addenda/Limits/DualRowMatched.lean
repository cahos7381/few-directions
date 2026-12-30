module

public import Addenda.Limits.DualRowMerge

/-!
# All matching parities from two arcs with common step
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

theorem center_size (hr : 2≤q) (hs : q≤p) (ht : p≤q+1) (hk : 2*p≤k+2*q)
    (hb : k≤2*p-3) (h : N+k=2*e) (hl : k+2*q-3<e)
    (hu : e+(p+q-1)≤N+1) (hg : IsPrimitiveRoot g N) :
    (bands g (g^e) p q).card=k+2*q-3+(p+q-1) := by
  have hp : 0<N := by omega
  have hz := hg.ne_zero hp.ne'
  have hd := large_step hg le_rfl
  have hsq : (g^e)^2=g^k := by rw [←pow_mul,mul_comm,←h,pow_add,hg.pow_eq_one,one_mul]
  rw [regroup,merge hsq (by omega) (by omega) hb hk,
    card_union_of_disjoint (middle_out hd hz hl hu),
    tile_size hd hz hz (by omega),tile_size hd hz (pow_ne_zero _ hz) (by omega)]

theorem matched (hn : 5≤n) (hl : 2*n≤m+2) (hm : m+7≤3*n)
    (he : Even m) (hN : m≤N) (hp : N%2=n%2) : Realized n m 2 N := by
  let p := (n+1)/2
  let q := n/2
  let k := m+4-2*n+(p-q)
  let e := (N+k)/2
  rw [Nat.even_iff] at he
  have h₁ : p+q=n := by unfold p q;omega
  have h₂ : 2≤q := by unfold q;omega
  have h₃ : q≤p := by unfold p q;omega
  have h₄ : p≤q+1 := by unfold p q;omega
  have h₅ : 2*p≤k+2*q := by unfold k;omega
  have h₆ : k≤2*p-3 := by unfold k;omega
  have h₇ : N+k=2*e := by unfold e k;omega
  have h₈ : k+2*q-3+(p+q-1)=m := by unfold k;omega
  have h₉ : k+2*q-3<e := by omega
  have h₁₀ : e+(p+q-1)≤N+1 := by omega
  have hn' : 0<N := by omega
  have hg := base_prim hn'
  have hz := hg.ne_zero hn'.ne'
  have hd := large_step hg le_rfl
  have ha : apart (Margin.base N) (Margin.base N^e) p q := by
    intro i hi j hj he'
    rw [←pow_add] at he'
    have := hd.inj hz (by omega) (by omega) he'
    omega
  have hu := center_size h₂ h₃ h₄ h₅ h₆ h₇ h₉ h₁₀ hg
  exact h₁ ▸ center_realized (N:=N) (by omega) (by omega) (by omega) (by omega)
    (by omega) h₃ h₄ (pow_ne_zero _ hz) ha (gap_in hn' hg _ _ _) (hu.trans h₈)

end Turn.DoubleArc

end Directions
