module

public import Lift30.Background.Supports.StrideRealize

/-!
# Prescribed runs for large polygons and for primes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Run

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}

def Possible (n m t N : ℕ) :=
  (m+4≤2*n ∧ FitsLow n m t N) ∨
  (2*n≤m+3 ∧ m+(t-2).choose 2≤n.choose 2)

theorem spectrum (hn : 5≤n) (ht : 2≤t) (hl : t≤n)
    (hN : limit n t≤N) (hg : IsPrimitiveRoot g N) :
    Has g N n m t ↔ Possible n m t N := by
  have hv := limit_lower n t
  by_cases hm : m+4≤2*n
  · rw [low_iff hn ht hm (by omega) hg,Possible]
    simp [hm,show ¬2*n≤m+3 by omega]
  rw [high_iff ht hl (by omega) hN hg,Possible]
  simp [hm,show 2*n≤m+3 by omega]

theorem prime_excludes (ht : 2≤t) (hm : m+4≤2*n) (hN : m+2<N)
    (hp : Nat.Prime N) (hf : FitsLow n m t N) : False := by
  obtain ⟨h,k,hh,hk,hd,hf⟩ := hf
  have hb : h≤(2*k-1)*h := Nat.le_mul_of_pos_left _ (by omega)
  rcases (Nat.dvd_prime hp).mp hd with h₁|h₁
  · rcases hf with ⟨-,hl⟩|⟨-,-,he,-⟩
    · omega
    rw [Nat.even_iff] at he;omega
  rcases hf with ⟨he,-⟩|⟨-,he,-⟩ <;> omega

theorem prime_iff (hn : 5≤n) (ht : 2≤t) (hl : t≤n)
    (hN : limit n t≤N) (hg : IsPrimitiveRoot g N) (hp : Nat.Prime N) :
    Has g N n m t ↔ 2*n≤m+3 ∧ m+(t-2).choose 2≤n.choose 2 := by
  rw [spectrum hn ht hl hN hg]
  refine ⟨fun h => h.resolve_left ?_,Or.inr⟩
  rintro ⟨hm,hf⟩
  exact prime_excludes ht hm (by have := limit_lower n t;omega) hp hf

theorem host_exact (hn : 5≤n) (ht : 2≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (h : Has g N n m t) :
    ∃ S : Finset ℂ, S⊆roots N ∧ arc g t⊆S ∧ S.card=n ∧ (lines S).card=m ∧ ExactOrder S N := by
  obtain ⟨S,hs,ha,hc,hm⟩ := h
  exact ⟨S,hs,ha,hc,hm,Run.exact ht (by omega) hp hg hs ha⟩

theorem all_large (hn : 5≤n) (hm : 2*n≤m+3) (hu : m≤n.choose 2)
    (hN : limit n 2≤N) :
    ∃ S : Finset ℂ, S.card=n ∧ (lines S).card=m ∧ ExactOrder S N := by
  have hp : 0<N := by have := limit_lower n 2;omega
  have hg := isPrimitiveRoot_exp N hp.ne'
  obtain ⟨P,-,-,hc,hv,he⟩ := host_exact hn (t:=2) le_rfl hp hg
    (realize le_rfl (by omega) hm (by simpa) hN hg)
  exact ⟨P,hc,hv,he⟩

end Turn.Run

end Directions
