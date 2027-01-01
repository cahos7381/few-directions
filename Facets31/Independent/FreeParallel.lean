/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.FreeSpectrum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Free

open Real Fibres
variable {T : Finset Point} {p z w : Point} {A W : Finset ℂ}
variable {d r k n b s : ℕ} {S : Finset Chart} {a : ℝ}

theorem parallel_block (hs : ∀ g∈S, g.1=1) (hn : 1≤n) :
    ∃ D : Algebraic.Block S n, D.size ≤ n^S.card := by
  obtain ⟨B,h₀,hc,hm⟩ := Algebraic.additive (S.image Prod.snd) hn
  have hx : ∀ g∈S,n*(({1} : Finset ℂ).image (g.1*·) \ {1}).card ≤ 1 := by
    intro g hg; simp [hs _ hg]
  have hu (g : Chart) (hg : g∈S) (t : ℂ) (ht : t∈({1} : Finset ℂ)) :
      n*(B.image (·+1*g.2/t) \ B).card ≤ B.card := by
    rw [mem_singleton.mp ht,div_one,one_mul,mul_comm]
    exact (Nat.le_div_iff_mul_le hn).mp (hm _ (mem_image_of_mem _ hg)).2
  let D : Algebraic.Block S n := ⟨{1},B,1,one_ne_zero,by simp,h₀,
    fun _ h => (mem_singleton.mp h).symm ▸ one_ne_zero,hx,hu⟩
  exact ⟨D,by simpa [Algebraic.Block.size,D] using hc.trans (Nat.pow_le_pow_right hn card_image_le)⟩

theorem parallel_fill (hs : ∀ g∈S,g.1=1) (hn : 1≤n)
    (hw : W.card≤k) (hk : n^(S.card+2)≤k) :
    ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      ((ComplexGap.Two.joint S A).card:ℝ)/k ≤ Wulff.factor S.card S.card ((1:ℕ):ℝ) W.card n/n := by
  obtain ⟨D,hD⟩ := parallel_block hs hn
  rw [pow_add] at hk
  apply Wulff.fill (d:=S.card) S hn (by decide : 1≤1) D.size_pos hw ((Nat.mul_le_mul_right _ hD).trans hk)
  intro j
  obtain ⟨X,hx,he⟩ := D.many (fun _ hg => by rw [hs _ hg];exact one_ne_zero) j
  refine ⟨X,hx,?_⟩
  have hu : ComplexGap.Two.joint S X ⊆ S.biUnion (fun g => X.image (act g) \ X) := by
    intro x h
    obtain ⟨hu,hx⟩ := mem_sdiff.mp h
    obtain ⟨g,hg,h⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨g,hg,mem_sdiff.mpr ⟨h,hx⟩⟩
  rw [one_mul,one_mul]
  apply (Nat.mul_le_mul_left _ ((card_le_card hu).trans card_biUnion_le)).trans
  rw [mul_sum]
  exact (sum_le_sum he).trans_eq (by rw [sum_const,smul_eq_mul];ring)


end Free

end Levels

end ComplexGap

end Directions.Critical
