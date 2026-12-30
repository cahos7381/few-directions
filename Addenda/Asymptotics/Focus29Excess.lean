module

public import Addenda.Asymptotics.Focus29Quiet

/-!
# Short witnesses for excessive rank growth

The first rank past the proposed bound lies no farther away in slope.
One can charge every failure to an interval of bounded rank length.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Steps Burst

variable {S U V : Finset ℝ} {μ d e a b : ℝ} {s : ℝ → ℝ}
    {H W C A L R M K i j : ℕ}


def Excess (S : Finset ℝ) (A M : ℕ) (μ d : ℝ) (forward : Bool) : Prop :=
  ∃ R ≤ M+1, ∃ z ∈ S, |μ*(z-d)| ≤ R ∧
    if forward then rank S z = rank S d+A*(R+1)+1 else rank S d = rank S z+A*(R+1)+1

theorem short (hd : d ∈ S) (hm : 0 < μ) (hc : ¬CountTo S A M μ d) :
    Excess S A M μ d true ∨ Excess S A M μ d false := by
  unfold CountTo CountAt at hc
  push Not at hc
  obtain ⟨r,hr,x,hx,ht,h⟩ := hc
  by_cases hg : rank S x ≤ rank S d+A*(r+1)
  · have hl := h hg
    let i := rank S d-(A*(r+1)+1)
    have hb := rank_lt hd
    obtain ⟨y,hy,he⟩ := at_rank S i (by unfold i; omega)
    have h₁ := ordered hx hy (by unfold i at he; omega)
    have h₂ := ordered hy hd (by unfold i at he; omega)
    right
    refine ⟨r,hr,y,hy,?_,?_⟩
    · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr h₂))]
      linarith only [(abs_le.mp ht).1,mul_le_mul_of_nonneg_left h₁ hm.le]
    simp only [Bool.false_eq_true, ite_false]
    unfold i at he
    omega
  have hb := rank_lt hx
  obtain ⟨y,hy,he⟩ := at_rank S (rank S d+A*(r+1)+1) (by omega)
  have h₁ := ordered hd hy (by omega)
  have h₂ := ordered hy hx (by omega)
  left
  refine ⟨r,hr,y,hy,?_,he⟩
  rw [abs_of_nonneg (mul_nonneg hm.le (sub_nonneg.mpr h₁))]
  linarith only [(abs_le.mp ht).2,mul_le_mul_of_nonneg_left h₂ hm.le]

def cost (H C : ℕ) := 2*(H+1)*(C+1)

def horizon (H A M : ℕ) := H+A*(M+2)+M+1

theorem short_cost (hC : 0 < C)
    (hd : Steady S H C W μ d) (hu : ∀ x ∈ U, Steady S H C W (s x) x)
    (ha : a ∈ S) (hb : b ∈ S) (ht : μ*(b-a) ≤ R)
    (h₁ : rank S b+H ≤ rank S d+W) (h₂ : rank S d+H ≤ rank S a+W)
    (h₃ : ∀ x ∈ U, rank S a ≤ rank S x ∧ rank S x ≤ rank S b) :
    U.card ≤ cost H C*(R+1) := by
  have hm := hd.2.1
  have hc : 0 < (C:ℝ)*μ := by positivity
  have hh : (C:ℝ)*μ*(b-a) ≤ ↑(C*R) := by
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
  apply le_trans (b := 2*(H+1)*(C*R+1))
  · apply packing hc ha hb hh
    intro x hx
    obtain ⟨hl,hr⟩ := h₃ x hx
    exact ⟨(hu x hx).1,hd.transfer (hu x hx) (by omega) (by omega),hl,hr⟩
  unfold cost
  rw [mul_assoc (2*(H+1))]
  exact Nat.mul_le_mul_left _ (by nlinarith)

end Directions.BandGap.Escape28.Clock.Focus
