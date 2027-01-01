/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Simplex.MixedSharpLimit

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Uniform upper estimate for affine systems admitting a fixed word bound. -/

namespace ComplexGap

namespace MixedSharp

open Wulff
open scoped Topology

variable {d r n b k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x : ℂ}

open Real Two

variable {s w : ℕ} {a : ℝ}

/-- The capacity bounds are fixed before the coefficients, the maps and the marks. -/
theorem uniform (d r b c m s w : ℕ) (hb : 1≤b) (hc : 1≤c) (ha : rate d r b<a) :
    ∀ᶠ k : ℕ in atTop,∀ q : Fin (d+1) → ℂˣ,(q 0:ℂ)=b →
      ∀ S : Finset Chart,S.card≤s → Allowed S q → ∀ D : Data S q r,D.c≤c → D.m≤m →
      ∀ W : Finset ℂ,W.card≤w → ∃ A : Finset ℂ,W⊆A ∧ A.card=k ∧
        (((joint S A).card:ℝ)/k)^(d+1)*log k<a := by
  filter_upwards [scale d r b c m s w hb hc ha] with k hk
  obtain ⟨hw,n,hn,hcap,hscore⟩ := hk
  intro q hq S hs hA D hC hM W hW
  obtain ⟨Y,h₀,hY,hi⟩ := blocks D hb hq hC hM hn
  have hp := Nat.mul_pos (card_pos.mpr (show (levels q n).Nonempty from ⟨_,Wulff.one q n⟩))
    (card_pos.mpr (show Y.Nonempty from ⟨_,h₀⟩))
  obtain ⟨X,hX,hk,hj⟩ := Wulff.fill S hn hn hp (hW.trans hw) (hY.trans hcap) (many hA hi h₀)
  refine ⟨X,hX,hk,lt_of_le_of_lt ?_ hscore⟩
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  apply hj.trans
  unfold factor
  gcongr

theorem affine (hb : 1≤b) (hq : (q 0:ℂ)=b) (v : Fin r → ℂ)
    (hs : Allowed S q) (ht : ∀ g∈S,g.2∈Submodule.span ℤ (letters q v))
    (ha : rate d r b<a) (w : ℕ) :
    ∀ᶠ k : ℕ in atTop,∀ W : Finset ℂ,W.card≤w →
      ∃ A : Finset ℂ,W⊆A ∧ A.card=k ∧ (((joint S A).card:ℝ)/k)^(d+1)*log k<a := by
  obtain ⟨D⟩ := Wulff.data v ht
  filter_upwards [uniform d r b D.c D.m S.card w hb D.pos ha] with k hk
  exact hk q hq S le_rfl hs D le_rfl le_rfl

end MixedSharp

end ComplexGap

end Directions.Critical
