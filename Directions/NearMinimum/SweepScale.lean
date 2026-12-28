module

public import Directions.NearMinimum.SweepOrdinary

/-!
# Integer optimization of the point–conic incidence bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sweep

open scoped Classical

variable {α : Type*} {E F : Finset α} {w : α → ℕ} {e f : α}
    {n k b i j t u m : ℕ}

open Corners

variable {O : Finset ℂ} {q : α → Coeff} {R M N I' : ℕ}

namespace Balance

theorem scale (hn : 0 < N) (M : ℕ) :
    ∃ R : ℕ, 2 ≤ R ∧ 8*M^2 ≤ N*R^9 ∧ (R = 2 ∨ N*R^9 ≤ 4096*M^2) := by
  have hx : ∃ r : ℕ, 2 ≤ r ∧ 8*M^2 ≤ N*r^9 :=
    ⟨8*M^2+2,by omega,le_trans (by omega : 8*M^2 ≤ 8*M^2+2)
      ((Nat.le_self_pow (by decide : 9 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ hn))⟩
  let R := Nat.find hx
  obtain ⟨hr,hk⟩ : 2 ≤ R ∧ 8*M^2 ≤ N*R^9 := Nat.find_spec hx
  refine ⟨R,hr,hk,?_⟩
  by_cases h : R = 2
  · exact Or.inl h
  right
  have hu : N*(R-1)^9 < 8*M^2 := lt_of_not_ge fun hh =>
    Nat.find_min hx (show R-1 < R by omega) ⟨by omega,hh⟩
  have hv := Nat.pow_le_pow_left (show R ≤ 2*(R-1) by omega) 9
  rw [mul_pow] at hv
  linarith only [hu,Nat.mul_le_mul_left N hv]

theorem floor_fifth (hm : 0 < M) (hu : M ≤ R^5) :
    ∃ T, 0 < T ∧ T ≤ R ∧ M ≤ T^5 ∧ T^5 ≤ 32*M := by
  have hx : ∃ t, M ≤ t^5 := ⟨R,hu⟩
  let T := Nat.find hx
  have h : M ≤ T^5 := Nat.find_spec hx
  have ht : 0 < T := by
    by_contra! hz
    rw [show T = 0 by omega,zero_pow (by decide)] at h
    omega
  refine ⟨T,ht,Nat.find_min' hx hu,h,?_⟩
  by_cases h₁ : T = 1
  · rw [h₁,one_pow];omega
  have h₂ : (T-1)^5 < M := lt_of_not_ge <| Nat.find_min hx (show T-1 < T by omega)
  have h₃ := Nat.pow_le_pow_left (show T ≤ 2*(T-1) by omega) 5
  rw [mul_pow] at h₃
  omega

theorem columns (h : R = 2 ∨ N*R^9 ≤ 4096*M^2) :
    (74*N*R^4-1184*N)^9 ≤ 4096^9*N^5*M^8 := by
  rcases h with rfl|h
  · rw [show 74*N*2^4=1184*N by ring,Nat.sub_self,zero_pow (by decide)]
    exact Nat.zero_le _
  apply (Nat.pow_le_pow_left (Nat.sub_le _ _) 9).trans
  calc
    _ = 74^9*N^5*(N*R^9)^4 := by ring
    _ ≤ 74^9*N^5*(4096*M^2)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = (74^9*4096^4)*(N^5*M^8) := by ring
    _ ≤ 4096^9*(N^5*M^8) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem curves (hr : 0 < R) (h : 8*M^2 ≤ N*R^9) :
    (12577*M^2/R^5)^9 ≤ 4096^9*N^5*M^8 := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (R^5)^9)
  rw [←mul_pow]
  calc
    _ ≤ (12577*M^2)^9 := Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _
    _ = 12577^9*M^18 := by ring
    _ ≤ (4096^9*8^5)*M^18 := Nat.mul_le_mul_right _ (by decide)
    _ = 4096^9*M^8*(8*M^2)^5 := by ring
    _ ≤ 4096^9*M^8*(N*R^9)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by ring

theorem bound (hn : 0 < N)
    (hs : ∀ R : ℕ, 2 ≤ R → R^5*I' ≤ R^5*(74*N*R^4+1280*M)+12577*M^2) :
    (I'-1280*(N+M))^9 ≤ 8192^9*N^5*M^8 := by
  obtain ⟨R,hr,hk,hu⟩ := scale hn M
  let x := 74*N*R^4-1184*N
  let y := 12577*M^2/R^5
  have hr' : 0 < R := by omega
  have hx : x^9 ≤ 4096^9*N^5*M^8 := columns hu
  have hy : y^9 ≤ 4096^9*N^5*M^8 := curves hr' hk
  have h : I'-(74*N*R^4+1280*M) ≤ y := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < R^5)).mpr
    rw [Nat.sub_mul,mul_comm I',mul_comm _ (R^5)]
    exact Nat.sub_le_iff_le_add'.mpr (hs R hr)
  have hm : max x y ^9 ≤ 4096^9*N^5*M^8 := by
    rcases le_total x y with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  have ht : I'-1280*(N+M) ≤ 2*max x y := by unfold x y at *;omega
  apply (Nat.pow_le_pow_left ht 9).trans
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ hm).trans (by ring_nf;exact le_rfl)

end Balance


namespace Ordinary

variable (a : Ordinary E O q)
include a

theorem cutoff (hs : Set.InjOn re ↑O) (hr : 2 ≤ R) :
    R^5*(∑ e ∈ E, (locus O (q e)).card) ≤ R^5*(74*O.card*R^4+1280*E.card)+12577*E.card^2 := by
  by_cases he : E.card = 0
  · simp [card_eq_zero.mp he]
  rcases le_total E.card (R^5) with h|h
  · obtain ⟨T,ht,hu,hv,hw⟩ := Balance.floor_fifth (by omega) h
    apply le_trans _ (Nat.le_add_right ..)
    apply Nat.mul_le_mul_left
    have hx := Nat.mul_le_mul_left (37*O.card) (Nat.pow_le_pow_left hu 4)
    linarith only [a.global hs ht hv,hx,hw,Nat.zero_le (O.card*R^4)]
  have hi := (a.family hs hr).incidence (by omega)
  simp only [one_mul,sum_const,smul_eq_mul,mul_one] at hi
  linarith only [hi,Nat.mul_le_mul_left (R^5) h,Nat.zero_le (R^5*E.card)]

theorem incidence :
    ((∑ e ∈ E, (locus O (q e)).card)-1280*(O.card+E.card))^9 ≤ 8192^9*O.card^5*E.card^8 := by
  obtain ⟨F,p,hs,b,h⟩ := a.separate
  by_cases ho : O.card = 0
  · simp [card_eq_zero.mp ho,locus]
  have ht := Balance.bound (N := (O.image F).card) (M := E.card)
    (I' := ∑ e ∈ E, (locus (O.image F) (p e)).card)
    (by rw [card_image_of_injective _ F.injective];omega) (fun _ hr => b.cutoff hs hr)
  simpa only [h,card_image_of_injective _ F.injective] using ht

end Ordinary

end Sweep

end Directions
