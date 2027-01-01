/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Algebraic.MixAlgScale

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Uniform simplex bound for affine systems. -/

namespace ComplexGap

namespace MixedMahler

open Wulff Real Polynomial
open scoped Topology Pointwise

variable {d r n k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x u : ℂ} {P : ℤ[X]}

open Two

variable {a : ℝ}

def rate (d r : ℕ) (P : ℤ[X]) : ℝ :=
  r*log (Two.M P)*((d:ℝ)+1)^(d+1)/(d+1).factorial

/-- All word parameters and the mark count are fixed before the maps, coordinates and marks. -/
theorem uniform (d r c m s w : ℕ) (hp : P≠0) (hc : 1≤c) (ha : rate d r P<a) :
    ∀ᶠ k : ℕ in atTop,∀ q : Fin (d+1) → ℂˣ,aeval (q 0:ℂ) P=0 →
      ∀ S : Finset Chart,S.card≤s → Allowed S q → ∀ D : Data S q r,D.c≤c → D.m≤m →
      ∀ W : Finset ℂ,W.card≤w → ∃ A : Finset ℂ,W⊆A ∧ A.card=k ∧
        (((joint S A).card:ℝ)/k)^(d+1)*log k<a := by
  have hM := log_nonneg (M_one hp)
  have h₀ : 0≤a₀ d r P := by unfold a₀;positivity
  have hf : Tendsto (fun n : ℕ => Wulff.factor (d+1:ℕ) s n w n)
      atTop (𝓝 (↑(d+1:ℕ):ℝ)) := by
    simpa only [Wulff.factor,add_zero] using
      ((vanishes s).const_add (↑(d+1:ℕ):ℝ)).add (vanishes (s*((w:ℝ)+1)))
  have hprice : (↑(d+1:ℕ):ℝ)^(d+1)*a₀ d r P<a := by
    apply lt_of_eq_of_lt _ ha
    unfold rate a₀
    push_cast
    ring
  have hscale := scale (Good:=fun _ => True) d (m+2+d) h₀
    (G_nonneg r P.natDegree zero_le_one (Nat.one_le_cast.mpr hc))
    (L_ge d r P.natDegree zero_le_one) hf
    (Eventually.of_forall (fun _ => ⟨trivial,by unfold Wulff.factor;positivity⟩)) hprice
  filter_upwards [hscale,eventually_ge_atTop w] with k hk hw
  obtain ⟨hk,n,hn,_,hcap,hscore⟩ := hk
  intro q hq S hs hA D hC hM W hW
  obtain ⟨Y,h₀,hY,hi⟩ := simplex D hp hq hC hM hn
  have hp := Nat.mul_pos (card_pos.mpr (show (levels q n).Nonempty from ⟨_,Wulff.one q n⟩))
    (card_pos.mpr (show Y.Nonempty from ⟨_,h₀⟩))
  have hn' : 1≤n := by omega
  obtain ⟨X,hX,hk,hj⟩ := Wulff.fill S hn' hn' hp (hW.trans hw)
    (enough hk hn' h₀ (hY.trans hcap)) (many hA hi h₀)
  refine ⟨X,hX,hk,lt_of_le_of_lt ?_ hscore⟩
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  apply hj.trans
  unfold Wulff.factor
  gcongr

theorem affine (hp : P≠0) (hz : aeval (q 0:ℂ) P=0) (v : Fin r → ℂ)
    (hs : Allowed S q) (ht : ∀ g∈S,g.2∈Submodule.span ℤ (letters q v))
    (ha : rate d r P<a) (w : ℕ) :
    ∀ᶠ k : ℕ in atTop,∀ W : Finset ℂ,W.card≤w →
      ∃ A : Finset ℂ,W⊆A ∧ A.card=k ∧ (((joint S A).card:ℝ)/k)^(d+1)*log k<a := by
  obtain ⟨D⟩ := Wulff.data v ht
  filter_upwards [uniform d r D.c D.m S.card w hp D.pos ha] with k hk
  exact hk q hz S le_rfl hs D le_rfl le_rfl

end MixedMahler

end ComplexGap

end Directions.Critical
