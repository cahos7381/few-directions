module

public import Addenda.Angles.AngleRayRelax

/-!
# A small integer separator in a prescribed half space
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleRay

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}
open AngleGrid

variable {f : Fin (n+1) → ℝ} {z : Fin (n+1) → ℤ} {M : ℕ}

theorem tiny (hf : normalized 0 f) : ∃ N : ℕ,N≤2^n ∧ ∃ v,weakGrid 0 f N v := by
  have hh : 0<up (Pi.single 0 1) ⬝ᵥ scaleVec f := by
    rw [up_single,single_dotProduct,scale_zero,one_mul];exact zero_lt_one
  obtain ⟨z,hz,hb,_,hr⟩ := direction hf hh
  have he : ((z 0).toNat:ℤ)≤2^n := by rwa [Int.toNat_of_nonneg hz.le]
  exact ⟨(z 0).toNat,by exact_mod_cast he,readout z,by omega,by simp [readout],hr.relax hz⟩

theorem distinct (hf : normalized 0 f) (hM : 0<M) (hz : z 0=0) (hh : f≠fractions M z) :
    ∃ N : ℕ,N≤2^n ∧ ∃ v,weakGrid 0 f N v ∧ fractions N v≠fractions M z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hh
  have hn : i≠0 := by
    intro he
    rw [he,hf.1,normalize_eq_zero M z hz] at hi
    exact hi rfl
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  have he : (M:ℝ)*fractions M z i=(z i:ℝ) := by rw [fractions,mul_div_cancel₀ _ hm.ne']
  rcases hi.lt_or_gt with h|h
  · have ht : 0<((-M:ℤ):ℝ)*f i-((-z i:ℤ):ℝ) := by
      push_cast;linarith [mul_lt_mul_of_pos_left h hm]
    obtain ⟨N,hb,v,hv,hs⟩ := constrained hf i hn _ _ ht
    refine ⟨N,hb,v,hv,fun e => ?_⟩
    rw [e] at hs
    push_cast at hs
    linarith
  have ht : 0<((M:ℤ):ℝ)*f i-(z i:ℝ) := by
    push_cast;linarith [mul_lt_mul_of_pos_left h hm]
  obtain ⟨N,hb,v,hv,hs⟩ := constrained hf i hn _ _ ht
  refine ⟨N,hb,v,hv,fun e => ?_⟩
  rw [e] at hs
  push_cast at hs
  linarith

def tinyCost (n : ℕ) := 2^(n-1)
def secondCost (n : ℕ) := ceilingSize n+tinyCost n

theorem number [Fintype ι] (a : ι) : ∃ n, Fintype.card ι=n+1 ∧
    ∃ e : ι ≃ Fin (n+1),e a=0 := by
  have hc := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨a⟩)
  have ht : Fintype.card ι=Fintype.card ι-1+1 := by omega
  let e := Fintype.equivFinOfCardEq ht
  exact ⟨_,ht,e.trans (Equiv.swap (e a) 0),by simp⟩

end AngleRay

end Directions
