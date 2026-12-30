/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpModels
public import Lift30.Incidence.CapSharpStable

/-!
# An interval of exact direction counts for both maximal exception counts
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound Trim
variable {a k m n e D : ℕ}

/-- Peak on the complete polygon (if a is even) or with one vertex missing. -/
def base (a k : ℕ) := (k+1)*(a+a%2) + k^2

/-- Prescribing how many vertices have lost their antipodes. -/
theorem fixed_imbalance (hk : 1 ≤ k) (ha : 2*k+6 ≤ a) {b : ℕ}
    (hb : b+4 ≤ a) (he : Even (a+b))
    (hl : (k+1)*(a+b)+k^2 ≤ m+k) (hu : m+b+4 ≤ (k+1)*(a+b)+k^2+a) :
    ∃ (P A : Finset ℂ) (h : ℕ), A.card = a ∧ imbalance A = b ∧
      Partners P A k h m ∧ m ≤ peak A (k+1) h ∧ peak A (k+1) h ≤ m+k := by
  let M := (k+1)*(a+b)+k^2
  let l := (m-M+1)/2
  let h := a + 2*l + b
  let δ := M + 2*l - m
  have hd : δ ≤ k := by unfold δ l M;omega
  have hm : m+δ = M + 2*l := by unfold δ l M;omega
  have hh : 0 < h := by unfold h;omega
  have he' : Even h := by rw [Nat.even_iff] at he ⊢;unfold h;omega
  obtain ⟨A,ht,hc,hb'⟩ := cut hh he' (show a + 2*l + b = h from rfl)
    (by unfold h l M;omega) (by omega)
  have hp : m+δ = peak A (k+1) h := by
    have hs := card_le_card (show A ⊆ both A from subset_union_left)
    have hA : (both A).card = a+b := by unfold imbalance at hb';omega
    rw [hm,peak,hA,Nat.add_sub_cancel]
    unfold M h
    ring
  obtain ⟨P,g⟩ := partners hh he' ht (by omega) (by omega) hd hp
  exact ⟨P,A,h,hc,hb',g,by omega,by omega⟩

/-- A full interval on a symmetric or once-punctured symmetric trace. -/
theorem interval (hk : 1 ≤ k) (ha : 2*k+6 ≤ a)
    (hl : base a k ≤ m+k) (hu : m+a%2+4 ≤ base a k+a) :
    ∃ (P A : Finset ℂ) (h : ℕ), A.card = a ∧ imbalance A = a%2 ∧
      Partners P A k h m ∧ m ≤ peak A (k+1) h ∧ peak A (k+1) h ≤ m+k :=
  fixed_imbalance hk ha (by omega) (by rw [Nat.even_iff];omega) hl hu

/-- Allowing the imbalance to vary extends the interval up to within
a linear term of twice the number of vertices times the coefficient k+1. -/
theorem wide (hk : 1 ≤ k) (ha : 2*k+6 ≤ a)
    (hl : base a k ≤ m+k) (hu : m+4*(k+1) ≤ 2*(k+1)*a) :
    ∃ (P A : Finset ℂ) (h : ℕ), A.card = a ∧ Partners P A k h m ∧
      m ≤ peak A (k+1) h ∧ peak A (k+1) h ≤ m+k := by
  let t := m+k-base a k
  let j := t/(2*(k+1))
  let b := a%2+2*j
  have hd : 0 < 2*(k+1) := by omega
  have h₁ : 2*(k+1)*j ≤ t := Nat.mul_div_le _ _
  have h₂ : t < 2*(k+1)*(j+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hM : (k+1)*(a+b)+k^2 = base a k + 2*(k+1)*j := by unfold b base;ring
  have hlo : (k+1)*(a+b)+k^2 ≤ m+k := by rw [hM];unfold t at h₁;omega
  have hb : b+4 ≤ a := by
    by_contra! h
    have := Nat.mul_le_mul_left (k+1) (show a ≤ b+3 by omega)
    linarith only [this,hlo,hu,Nat.zero_le (k^2)]
  have hhi : m+b+4 ≤ (k+1)*(a+b)+k^2+a := by
    by_cases hh : b+k+5 ≤ a
    · rw [hM]
      rw [mul_add,mul_one] at h₂
      unfold t at h₂
      omega
    have := Nat.mul_le_mul_left k (show a ≤ b+k+4 by omega)
    linarith only [this,hu]
  obtain ⟨P,A,h,hc,_,g,hg⟩ := fixed_imbalance hk ha hb
    (by rw [Nat.even_iff];unfold b;omega) hlo hhi
  exact ⟨P,A,h,hc,g,hg⟩

theorem exact_endpoint (hd : 2 ≤ D) (hn : 4*D+3 ≤ n) (he : e ≤ 1) :
    ∃ (P A : Finset ℂ) (h : ℕ), A.card+2*(D-1)+e=n ∧
      Partners P A (D-1) h (D*n) := by
  let k := D-1
  let a := n-2*k-e
  have hk : 1 ≤ k := by unfold k;omega
  have hD : D=k+1 := by unfold k;omega
  have h₁ : a+2*k+e=n := by unfold a;omega
  have hl : base a k ≤ D*n+k := by
    have hs := Nat.mul_le_mul_left (k+1) (show a+a%2 ≤ a+1 by omega)
    have ht := Nat.mul_le_mul_left (k+1) (show a+2*k ≤ n by omega)
    unfold base
    rw [hD]
    linarith only [hs,ht,hk,Nat.zero_le (k^2)]
  have hu : D*n+4*(k+1) ≤ 2*(k+1)*a := by
    have hs := Nat.mul_le_mul_left (k+1) (show n+4 ≤ 2*a by omega)
    rw [hD]
    linarith only [hs]
  obtain ⟨P,A,h,hc,g,_⟩ := wide hk (by omega) hl hu
  exact ⟨P,A,h,by omega,g⟩

theorem exact_gp (hd : 2 ≤ D) (hn : 4*D+3 ≤ n) :
    ∃ P A, Exact P A n (2*(D-1)) (D*n) ∧ LineBound (insert 0 P) 3 ∧
      Marked (insert 0 P) A (n+1) (2*D-1) (D*n) := by
  obtain ⟨P,A,_,hc,g⟩ := exact_endpoint hd hn (e:=0) (by decide)
  rw [Nat.add_zero] at hc
  refine ⟨P,A,by have h := g.exact;rwa [hc] at h,g.cap,?_⟩
  have h := g.marked
  rw [hc,show 2*(D-1)+1=2*D-1 by omega] at h
  exact h

theorem exact_cap (hd : 2 ≤ D) (hn : 4*D+3 ≤ n) :
    ∃ P A, LineBound P 3 ∧ Marked P A n (2*D-1) (D*n) ∧
      General (P.erase 0) ∧ codes (P.erase 0) = codes P := by
  obtain ⟨P,A,_,hc,g⟩ := exact_endpoint hd hn (e:=1) le_rfl
  have h := g.marked
  rw [hc,show 2*(D-1)+1=2*D-1 by omega] at h
  exact ⟨_,A,g.cap,h,by rw [erase_insert_eq_erase,erase_eq_of_notMem g.zero];exact g.exact.gen,
    g.centered.invariant.1⟩

end Directions.BandGap.Lift.CapSharp

