/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.SecondUpper.CGTaperBlock
public import Profile31.Any.CGAnyClosed
public import Profile31.Fill.CGFillRate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Taper

/-! Equal-size copies and exact filling. A short period of the
multiplicative levels is handled separately by an invariant block. -/

open Tail

variable {q : ℂ} {s n k : ℕ} {A B : Finset ℂ}

theorem blocks (hq : q≠0) (hs : 1≤s) (hn : 2≤n) (hv : n^n ≤ cap s n) :
    ∃ v : ℕ, 0<v ∧ v≤n*cap s n ∧ ∀ r : ℕ,
      ∃ A : Finset ℂ, A.card=r*v ∧ s*n*(joint A q).card ≤ (s+1)*A.card := by
  have hn' : 1≤n := by omega
  by_cases hi : Set.InjOn (fun i : ℕ => q^i) ↑(range n)
  · exact ⟨mass q s n,mass_pos q hs hn',mass_le ..,many hq hs hi⟩
  refine ⟨AnyFill.volume q n n,hn'.trans (AnyFill.volume_lower q hn' hn),?_,?_⟩
  · exact (AnyFill.volume_upper ..).trans (Nat.mul_le_mul_left n ((Fill.count_words ..).trans hv))
  intro r
  obtain ⟨A,hA,ht,hd⟩ := AnyFill.many_closed hq hn' hn hi r
  have hu : (joint A q).card ≤ Fill.edge (·+1) A + Fill.edge (q*·) A := card_union_le ..
  rw [hd,add_zero] at hu
  refine ⟨A,hA,?_⟩
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left s ((Nat.mul_le_mul_left _ hu).trans ht)).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ s))

theorem joint_any (A : Finset ℂ) (q : ℂ) : (joint A q).card ≤ 2*A.card := by
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add (Fill.edge_le ..) (Fill.edge_le ..))

theorem extend (hs : B ⊆ A) (q : ℂ) :
    (joint A q).card ≤ (joint B q).card + 2*(A \ B).card := by
  have he : B ∪ (A \ B) = A := by rw [union_sdiff_self_eq_union,union_eq_right.mpr hs]
  have hu := joint_union B (A \ B) q
  rw [he] at hu
  exact hu.trans (Nat.add_le_add_left (joint_any ..) _)

def rate (s n : ℝ) := (1+1/s)/n+5/n^2

theorem finite (hq : q≠0) (hs : 1≤s) (hn : 2≤n) (hv : n^n ≤ cap s n)
    (hk : 2 ≤ k) (hsz : n^3 * cap s n ≤ k) :
    ∃ A : Finset ℂ, 0 ∈ A ∧ 1 ∈ A ∧ A.card = k ∧
      ((1+(joint A q).card:ℕ):ℝ) ≤ (k:ℝ)*rate s n := by
  obtain ⟨v,hp,hu,h⟩ := blocks hq hs hn hv
  have huv : v*n^2 ≤ k := by
    apply (Nat.mul_le_mul_right _ hu).trans
    rw [show n*cap s n*n^2=n^3*cap s n by ring]
    exact hsz
  obtain ⟨B,hb,ht⟩ := h ((k-2)/v)
  have hbk : B.card ≤ k-2 := hb.trans_le (Nat.div_mul_le_self ..)
  obtain ⟨A,h₀,h₁,ha,hsu⟩ := Fill.extend hk hbk
  have hmiss : 1+2*(A \ B).card ≤ 5*v := by
    have hsum := card_sdiff_add_card_eq_card hsu
    have hrem := Nat.mod_add_div' (k-2) v
    have hl := Nat.mod_lt (k-2) hp
    omega
  have hc : 1+(joint A q).card ≤ (joint B q).card+5*v := by
    have ht' := extend hsu q
    omega
  have ht' : ((joint B q).card:ℝ) ≤ (k:ℝ)*((1+1/s)/n) := by
    have he : (s:ℝ)*n*(joint B q).card ≤ ((s:ℝ)+1)*k := by
      exact_mod_cast ht.trans (Nat.mul_le_mul_left _ (show B.card≤k by omega))
    field_simp
    linarith only [he]
  have hl : (v:ℝ) ≤ (k:ℝ)/(n:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^2)]
    exact_mod_cast huv
  refine ⟨A,h₀,h₁,ha,?_⟩
  have he : ((1+(joint A q).card:ℕ):ℝ) ≤ ((joint B q).card:ℝ)+5*v := by exact_mod_cast hc
  unfold rate
  simp only [div_eq_mul_inv] at ht' hl ⊢
  linarith only [he,ht',hl]

end Directions.Critical.ComplexGap.Taper
