module

public import Directions.Conic.SectorGain

/-!
# A rigidity threshold from one rectangle
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Views.Spread Observers
variable {P A B : Finset ℂ} {i j r D : ℕ} {x y u v : ℂ}

theorem turn_conic (hp : Regular P) {N : ℕ} (hr : 0 < r) (hd : 0 < D)
    (hm : (lines P).card ≤ N * (D*r))
    (hk : 2*(N*((P.card+P.card)*(3*r-1))+(turns P).card*(D*r)) <
      P.card*P.card - P.card)
    (hn : linearLimit 6 4 (budget D) < 6*r) :
    ∃ X ⊆ P, OnConic X ∧ 6*r ≤ factor D * X.card := by
  have hs : (slopeSet P).card ≤ (lines P).card := by
    rw [card_lines]
    exact card_image_le
  obtain ⟨b,_,U,hU,V,hV,hu,hv,_,sv,hc,_,_⟩ := turn_rectangle hp
    (Nat.mul_pos hd hr) (hs.trans hm) (by omega) hk
  obtain ⟨A,ha,hna⟩ := exists_subset_card_eq hu
  obtain ⟨B,hb,hnb⟩ := exists_subset_card_eq hv
  rw [Nat.add_mul,one_mul] at sv hc
  have hB : still P B (b*(D*r)) (b*(D*r)+D*r) :=
    fun _ hx _ hy => sv _ (hb hx) _ (hb hy)
  obtain ⟨X,hx,hQ,hx'⟩ := rectangular_conic hp (ha.trans hU) (hb.trans hV) hB hna hnb
    (fun x hx y hy => hc x (ha hx) y (hb hy)) hn
  exact ⟨X,hx.trans (union_subset (ha.trans hU) (hb.trans hV)),hQ,hx'⟩

theorem turn_rigid_param (hp : Regular P) {N v : ℕ} (hr : 0 < r) (hd : 0 < D)
    (hm : (lines P).card ≤ N * (D*r))
    (hk : 2*(N*((P.card+P.card)*(3*r-1))+(turns P).card*(D*r)) <
      P.card*P.card - P.card)
    (hn : linearLimit 6 4 (budget D) < 6*r)
    (hv : 3 ≤ v) (hvr : factor D * v ≤ 3*r)
    (ht : 2*10^93*P.card^7 ≤ v^10) (hn₀ : 1152000000 ≤ P.card)
    (hm₀ : 2*(lines P).card+3 < 3*P.card) :
    ∃ F : PlaneMap, P.image F ⊆ roots (lines P).card := by
  obtain ⟨X,hX,hQ,hc⟩ := turn_conic hp hr hd hm hk hn
  have hf : 0 < factor D := by unfold factor budget;positivity
  have hx : 2*v ≤ X.card := by
    apply Nat.le_of_mul_le_mul_left _ hf
    linarith only [hc,hvr]
  obtain ⟨V,hV,hc',hv'⟩ := Views.half_conic (hp.gen.mono hX) (by omega) hQ
  obtain ⟨A,ha,hq,he,-⟩ := linear_conic_tenth (D:=2) (by decide) hp.gen (hV.trans hX)
    hv' hn₀ (by omega) (ht.trans (Nat.pow_le_pow_left (by omega : v ≤ V.card) 10))
  apply Wiring.polygon_of_ellipse hp.gen _ (by omega) hm₀
  apply Corners.conic_rigid hp.gen ha (by omega) hq (by omega)
  nlinarith [show P.card ≤ 3*(2*A.card-(lines P).card) by omega]

theorem turn_budget {n T : ℕ} (hr : 0 < r) (hn : 96*r ≤ n)
    (ht : 768*T*r ≤ n*n) :
    ∃ N : ℕ, 2*n ≤ N*(96*r) ∧
      2*(N*((n+n)*(3*r-1))+T*(96*r)) < n*n-n := by
  let N := n/(48*r)+1
  have hu : n < N*(48*r) := (Nat.div_lt_iff_lt_mul (by omega : 0 < 48*r)).mp
    (Nat.lt_succ_self _)
  have hb : N*(48*r) ≤ n+48*r := by
    unfold N
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine ⟨N,by linarith only [hu],?_⟩
  have h₀ : 32*(N*r) ≤ n := by linarith only [hb,hn]
  have h₁ := Nat.mul_le_mul_left n h₀
  have h₂ := Nat.mul_le_mul_left (N*(n+n)) (Nat.sub_le (3*r) 1)
  have h₃ : 4*n ≤ n*n := by
    simpa only [Nat.mul_comm n 4] using Nat.mul_le_mul_right n (show 4 ≤ n by omega)
  have h₄ : 0 < n := by omega
  have h₅ : 2*(N*((n+n)*(3*r-1))+T*(96*r))+n < n*n := by
    linarith only [h₁,h₂,h₃,ht,h₄]
  omega

theorem turn_rigid (hp : Regular P) {v : ℕ} (hr : 0 < r) (hs : 96*r ≤ P.card)
    (hk : 768*(turns P).card*r ≤ P.card*P.card)
    (hn : linearLimit 6 4 (budget 96) < 6*r)
    (hv : 3 ≤ v) (hvr : factor 96 * v ≤ 3*r)
    (ht : 2*10^93*P.card^7 ≤ v^10) (hn₀ : 1152000000 ≤ P.card)
    (hm₀ : 2*(lines P).card+3 < 3*P.card) :
    ∃ F : PlaneMap, P.image F ⊆ roots (lines P).card := by
  obtain ⟨N,hN,h'⟩ := turn_budget hr hs hk
  exact turn_rigid_param hp hr (by decide : 0 < 96)
    ((show (lines P).card ≤ 2*P.card by omega).trans hN) h' hn hv hvr ht hn₀ hm₀

def growth := 2^11 * 10^93
def Rcost := (768 * factor 96)^10 * growth

theorem choose_size {n : ℕ} (hn : 0 < n) :
    ∃ v : ℕ, 3 ≤ v ∧ 2*10^93*n^7 ≤ v^10 ∧ v^10 ≤ growth*n^7 := by
  have h : ∃ v : ℕ, 2*10^93*n^7 ≤ v^10 :=
    ⟨_,Nat.le_self_pow (by decide : 10 ≠ 0) _⟩
  let v := Nat.find h
  have hv : 2*10^93*n^7 ≤ v^10 := Nat.find_spec h
  have h₀ : 3 ≤ v := by
    apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
    exact (show 3^10 ≤ 2*10^93 by decide).trans
      ((Nat.le_mul_of_pos_right _ (Nat.pow_pos hn)).trans hv)
  refine ⟨v,h₀,hv,?_⟩
  have hmin : (v-1)^10 < 2*10^93*n^7 :=
    Nat.lt_of_not_ge (Nat.find_min h (show v-1 < v by omega))
  calc
    _ ≤ (2*(v-1))^10 := Nat.pow_le_pow_left (by omega) _
    _ = 2^10*(v-1)^10 := mul_pow _ _ _
    _ ≤ 2^10*(2*10^93*n^7) := Nat.mul_le_mul_left _ hmin.le
    _ = _ := by unfold growth;ring

/-- A strict three-halves configuration with sufficiently few changes of side
is contained in the affine regular polygon of its actual number of directions.
The effective power is 13/10 in the sum over all labels. -/
theorem turn_rigid_thirteen (hp : Regular P)
    (hn : 1152000000 ≤ P.card)
    (hn' : (96*factor 96)^10 * growth ≤ P.card^3)
    (hn'' : (linearLimit 6 4 (budget 96)+1)^10 ≤ P.card^7)
    (hk : Rcost * (turns P).card^10 ≤ P.card^13)
    (hm : 2*(lines P).card+3 < 3*P.card) :
    ∃ F : PlaneMap, P.image F ⊆ roots (lines P).card := by
  obtain ⟨v,hv,h₁,h₂⟩ := choose_size (n := P.card) (by omega)
  let r := factor 96 * v
  have hf : 0 < factor 96 := by unfold factor budget;positivity
  have hvr : v ≤ r := Nat.le_mul_of_pos_left v hf
  have h₃ : linearLimit 6 4 (budget 96)+1 ≤ v := by
    apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
    exact hn''.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2*10^93)).trans h₁)
  have hs : 96*r ≤ P.card := by
    apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
    calc
      _ = (96*factor 96)^10 * v^10 := by unfold r;rw [← mul_assoc,mul_pow]
      _ ≤ (96*factor 96)^10 * (growth*P.card^7) := Nat.mul_le_mul_left _ h₂
      _ ≤ P.card^3*P.card^7 := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hn'
      _ = _ := by ring
  have hk' : 768*(turns P).card*r ≤ P.card*P.card := by
    apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
    calc
      _ = ((768*factor 96)^10 * (turns P).card^10) * v^10 := by unfold r;ring
      _ ≤ ((768*factor 96)^10 * (turns P).card^10) * (growth*P.card^7) :=
        Nat.mul_le_mul_left _ h₂
      _ = (Rcost * (turns P).card^10) * P.card^7 := by unfold Rcost;ring
      _ ≤ P.card^13*P.card^7 := Nat.mul_le_mul_right _ hk
      _ = _ := by ring
  exact turn_rigid hp (r := r) (by omega) hs hk' (by omega) hv
    (show r ≤ 3*r by omega) h₁ hn hm

end Directions.Wiring.Sectors
