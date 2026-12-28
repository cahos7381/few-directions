module

public import Directions.Conic.LoomColors

/-!
For any bounded coloring varying from block to block, at both ends
of almost every crossing there are long chains in both horizontal
directions in the color of the corresponding endpoint.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P A B X V U : Finset ℂ} {i j t k u p r s C D a b w q n L H : ℕ}
    {x y z : ℂ} {e : ℂ × ℂ} {d : Bool} {E : Finset (ℂ × ℂ)}

    {α : Type*} {c : ℕ → ℂ → α} [Fintype α]

def lonely (P : Finset ℂ) (L k : ℕ) (c : ℕ → ℂ → α) :=
  (pairs P).filter fun e =>
    ¬Mates P (groupOf P L e*L) ((groupOf P L e+1)*L) k (c (groupOf P L e)) e.1 e.2

theorem lonely_enclosed (hp : Regular P) (hh : L < q*(H+1)) (k : ℕ) (c : ℕ → ℂ → α) :
    OneEnclosed P ((lonely P L k c).filter (WideEdge P L (2*H))) L
      (16*q*k*Fintype.card α) := by
  intro b
  have hij : b*L ≤ (b+1)*L := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hh' : (b+1)*L-b*L < q*(H+1) := by simpa [Nat.add_mul] using hh
  apply color_screen hp hij hh' (c:=c b)
  intro e he
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_inter.mp he).1
  obtain ⟨h₁,h₃⟩ := mem_filter.mp h₁
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp h₁).1
  unfold WideEdge at h₂
  rw [group_slice he] at h₂ h₃
  refine ⟨hx,hy,?_⟩
  by_contra! h
  exact h₃ (mates_of_apart hp hx hy hij h₂ h.1 h.2)

theorem partners (α : Type*) [Fintype α] (hd : 2 ≤ D) (hq : 0 < q) (k : ℕ) :
    ∃ L N : ℕ, 0 < L ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ c : ℕ → ℂ → α, q*(lonely P L k c).card < P.card^2 := by
  let M := 8*q*(D+1)
  have hM : 0 < M := by unfold M;positivity
  obtain ⟨L,N,hl,hu⟩ := one_sparse hd (show 0 < 2*q by omega) (16*M*k*Fintype.card α)
  let H := L/M
  have hh : L < M*(H+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self _)
  refine ⟨L,N+L,hl,?_⟩
  intro P hp hn hm he c
  have h₁ := hu P hp (by omega) hm he _ ((filter_subset ..).trans (filter_subset ..))
    (lonely_enclosed hp hh k c)
  have h₂ := snugPairs_le hp hl (by omega) hm
    (show 4*q*(D+1)*(2*H) ≤ L from
      (show 4*q*(D+1)*(2*H) = M*H by unfold M;ring).le.trans (Nat.mul_div_le ..))
  have hs : lonely P L k c ⊆ (lonely P L k c).filter (WideEdge P L (2*H)) ∪
      snugPairs P L (2*H) := by
    intro e h
    by_cases hf : WideEdge P L (2*H) e
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hf⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp h).1,hf⟩)
  have h₃ := (card_le_card hs).trans (card_union_le ..)
  unfold lonely at h₃ ⊢
  linarith only [h₁,h₂,Nat.mul_le_mul_left (2*q) h₃]


end Directions.Wiring.Sectors
