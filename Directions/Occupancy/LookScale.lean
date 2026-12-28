module

public import Directions.Occupancy.Basic

/-!
# Parameters for the incidence bounds with a variable direction ratio
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views.Scale

variable {D n v r d J H k L T b o u w q : ℕ}

structure Range (D n r : ℕ) : Prop where
  pos : 0 < n
  factor : 0 < D
  le : r ≤ n
  lower : 5*10^27*D^9*n^5 ≤ r^7

theorem length (hd : 0 < D) (hn : 0 < n) (hv : v ≤ n)
    (hl : 7*10^29*D^9*n^5 ≤ v^7) (hs : v ≤ 2*r+4) (hr : r ≤ n) : Range D n r := by
  have h₁ := Nat.pow_le_pow_left hv 5
  have h₂ : 7*10^29*D^9*n^5 ≤ v^2*n^5 := by
    apply hl.trans
    rw [show v^7 = v^2*v^5 by ring]
    exact Nat.mul_le_mul_left _ h₁
  have h₃ := Nat.le_of_mul_le_mul_right h₂ (by positivity)
  have h₄ : 10000 ≤ v := by
    by_contra! h
    have := Nat.pow_le_pow_left (show v ≤ 10000 by omega) 2
    have := Nat.one_le_pow 9 D hd
    omega
  have h₅ : 100^7*v^7 ≤ 201^7*r^7 := by
    rw [←mul_pow,←mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  refine ⟨hn,hd,hr,?_⟩
  linarith only [h₅,hl,Nat.zero_le (D^9*n^5)]

theorem Range.core (h : Range D n r) : 5*10^27*D^6*n^5 ≤ r^7 :=
  le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right h.factor (by decide : 6 ≤ 9)))) h.lower

theorem Range.square (h : Range D n r) : 10^13*D^3*n ≤ r^2 := by
  have hn := h.pos
  have hd := h.factor
  have hr : r^7 ≤ (r^2)^2*n^3 := by
    rw [←pow_mul,show r^7 = r^4*r^3 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le _)
  by_contra! hx
  have he := Nat.mul_le_mul_right (n^3) (Nat.pow_le_pow_left hx.le 2)
  linarith only [h.core,hr,he,show 0 < D^6*n^5 by positivity]

theorem Range.big (h : Range D n r) : 10^13 ≤ r := by
  have h₁ := h.square
  have hm : 10^13*n ≤ r*n := by
    have he := Nat.mul_le_mul_left (10^13) (Nat.one_le_pow 3 D h.factor)
    rw [mul_one] at he
    exact (Nat.mul_le_mul_right _ he).trans (h₁.trans (by rw [pow_two];gcongr;exact h.le))
  exact Nat.le_of_mul_le_mul_right hm h.pos

theorem Range.cube (h : Range D n r) : 5*10^13*D^3*n^2 ≤ r^3 := by
  have hn := h.pos
  have hd := h.factor
  have hr : r^7 ≤ (r^3)^2*n := by
    rw [←pow_mul,show r^7 = r^6*r by ring]
    exact Nat.mul_le_mul_left _ h.le
  by_contra! hx
  have he := Nat.mul_le_mul_right n (Nat.pow_le_pow_left hx.le 2)
  linarith only [h.core,hr,he,show 0 < D^6*n^5 by positivity]

theorem div_pair {x y : ℕ} (hy : 0 < y) (hx : y ≤ x) :
    0 < x/y ∧ x/y*y ≤ x ∧ x ≤ 2*(x/y)*y := by
  have hm : 0 < x/y := Nat.div_pos hx hy
  have hh : x < (x/y+1)*y := (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self _)
  exact ⟨hm,Nat.div_mul_le_self _ _,hh.le.trans (Nat.mul_le_mul_right _ (by omega))⟩

structure Params (D n r J H k L : ℕ) : Prop where
  jpos : 0 < J
  hpos : 0 < H
  kpos : 0 < k
  lpos : 0 < L
  room : 4*J + 12*J^2 ≤ n
  cap : H^2 ≤ r
  saving : 25000*r ≤ J*H^2
  start : 40*D*n ≤ L*r
  stop : L*r ≤ 41*D*n
  high : 20000000*H*D^3*n^2 ≤ r^3
  left : 8000000*D^3*n^3 ≤ k^2*r^3
  right : 12000000000*k*D^3*n ≤ r^2

theorem integer_level (hn : 10^13 ≤ n) :
    ∃ J, 100000 ≤ J ∧ 4*J+12*J^2 ≤ n ∧ n ≤ 16*J^2 := by
  let J := Nat.sqrt (n/14)
  have hh : 100000 ≤ J := by
    apply Nat.le_sqrt'.mpr
    omega
  have h₁ : J^2 ≤ n/14 := Nat.sqrt_le' _
  have h₂ : n < (J+1)^2*14 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 14)).mp
    (Nat.lt_succ_sqrt' _)
  have hd : 100000 * J ≤ J*J := Nat.mul_le_mul_right _ hh
  have h₃ := (Nat.le_div_iff_mul_le (by decide : 0 < 14)).mp h₁
  exact ⟨J,hh,by nlinarith,by nlinarith⟩

theorem level (h : Range D n r) :
    ∃ J, 100000 ≤ J ∧ 4*J+12*J^2 ≤ n ∧ n ≤ 16*J^2 := integer_level (h.big.trans h.le)

theorem saving (h : Range D n r) (hj : n ≤ 16*J^2)
    (hu : r^3 ≤ 2*H*(20000000*D^3*n^2)) : 25000*r ≤ J*H^2 := by
  by_contra! he
  have hn := h.pos
  have hd := h.factor
  have h₁ := Nat.mul_le_mul hj (Nat.pow_le_pow_left hu 4)
  have h₂ := Nat.mul_le_mul_right (n*r^2) (Nat.mul_le_mul h.lower h.cube)
  have h₃ := Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_left he (by decide : 2 ≠ 0)) (by positivity : 0 < D^12*n^8)
  linarith only [h₁,h₂,h₃,Nat.zero_le (D^12*n^8*r^2)]

theorem cutoff (h : Range D n r) (hh : 100000 ≤ J) (hj : n ≤ 16*J^2) :
    ∃ H, 0 < H ∧ H^2 ≤ r ∧ 25000*r ≤ J*H^2 ∧ 20000000*H*D^3*n^2 ≤ r^3 := by
  have hn := h.pos
  have hd := h.factor
  have hc : 20000000*D^3*n^2 ≤ r^3 := by
    linarith only [h.cube,Nat.zero_le (D^3*n^2)]
  obtain ⟨hp,hl,hu⟩ := div_pair (by positivity) hc
  let H := r^3/(20000000*D^3*n^2)
  by_cases ht : H^2 ≤ r
  · exact ⟨H,hp,ht,saving h hj hu,by unfold H;linarith only [hl]⟩
  have hm : Nat.sqrt r < H := Nat.sqrt_lt'.mpr (lt_of_not_ge ht)
  have hp' : 0 < Nat.sqrt r := Nat.le_sqrt'.mpr (by change 1 ≤ r; have := h.big; omega)
  refine ⟨Nat.sqrt r,hp',Nat.sqrt_le' _,?_,?_⟩
  · have h₁ := Nat.lt_succ_sqrt' r
    have h₂ := Nat.mul_le_mul_right (Nat.sqrt r ^ 2) hh
    have h₃ := Nat.pow_le_pow_left (show Nat.sqrt r + 1 ≤ 2*Nat.sqrt r by omega) 2
    linarith
  have := Nat.mul_le_mul_right (20000000*D^3*n^2) hm.le
  unfold H at this
  linarith only [this,hl]

theorem parameters (h : Range D n r) : ∃ J H k L, Params D n r J H k L := by
  have hn := h.pos
  have hd := h.factor
  have hr : 0 < r := by have := h.big;omega
  obtain ⟨J,hJ,h₁,h₂⟩ := level h
  obtain ⟨H,hH,h₃,h₄,h₅⟩ := cutoff h hJ h₂
  have hc : 12000000000*D^3*n ≤ r^2 := by
    linarith only [h.square,Nat.zero_le (D^3*n)]
  obtain ⟨hk,h₆,h₇⟩ := div_pair (by positivity) hc
  let k := r^2/(12000000000*D^3*n)
  let L := 40*D*n/r+1
  refine ⟨J,H,k,L,by omega,hH,hk,Nat.succ_pos _,h₁,h₃,h₄,?_,?_,h₅,?_,?_⟩
  · exact ((Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self (40*D*n/r))).le
  · unfold L
    rw [add_mul,one_mul]
    have hn' := h.le.trans (Nat.le_mul_of_pos_left n hd)
    linarith only [Nat.div_mul_le_self (40*D*n) r,hn']
  · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < D^6*n^2)
    have hw := Nat.mul_le_mul_right (r^3) (Nat.pow_le_pow_left h₇ 2)
    unfold k
    linarith only [hw,h.lower,Nat.zero_le (D^9*n^5)]
  unfold k
  linarith only [h₆]

end Views.Scale

end Directions
