/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Mahler.AQNorm

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {q x y : ℂ} {H n i : ℕ}

namespace Height

private theorem nat_gap {i j : ℕ} (hi : i<H) (hj : j<H) :
    ‖(i:ℂ)-(j:ℂ)‖ ≤ (H:ℝ) := by
  rw [←Complex.ofReal_natCast,←Complex.ofReal_natCast,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_le]
  have hu : (i:ℝ)<H := by exact_mod_cast hi
  have hv : (j:ℝ)<H := by exact_mod_cast hj
  constructor <;> linarith [(Nat.cast_nonneg (α:=ℝ) i),(Nat.cast_nonneg (α:=ℝ) j)]


/-- Two words give one integer polynomial whose evaluations at all
conjugates satisfy the same coefficient bound. -/
theorem difference_poly (hx : x∈digits H q n) (hy : y∈digits H q n) :
    ∃ g : ℤ[X], g.natDegree ≤ n ∧ algebraMap ℚ⟮q⟯ ℂ (aeval (gen q) g)=x-y ∧
      ∀ σ : ℚ⟮q⟯ →ₐ[ℚ] ℂ, ‖σ (aeval (gen q) g)‖ ≤
        (n:ℝ)*H*(max 1 ‖σ (gen q)‖)^n := by
  induction n generalizing x y with
  | zero =>
    rw [digits,mem_singleton] at hx hy
    exact ⟨0,by simp,by simp [hx,hy],by simp⟩
  | succ n ih =>
    obtain ⟨i,hi,u,hu,rfl⟩ := digit_mem.mp hx
    obtain ⟨j,hj,v,hv,rfl⟩ := digit_mem.mp hy
    obtain ⟨g,hg,hz,hb⟩ := ih hu hv
    refine ⟨(i:ℤ[X])-(j:ℤ[X])+X*g,?_,?_,?_⟩
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_sub_le ..).trans (by simp)
      exact natDegree_mul_le.trans (by rw [natDegree_X];omega)
    · rw [map_add,map_sub,map_mul,map_natCast,map_natCast,aeval_X,
        map_add,map_sub,map_mul,map_natCast,map_natCast,gen_map,hz]
      ring
    intro σ
    rw [map_add,map_sub,map_mul,map_natCast,map_natCast,aeval_X,
      map_add,map_sub,map_mul,map_natCast,map_natCast]
    let t := max 1 ‖σ (gen q)‖
    have ht : 1≤t := le_max_left ..
    have hd : ‖σ (gen q)‖≤t := le_max_right ..
    have hh : (H:ℝ) ≤ H*t^(n+1) := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)
    calc
      _ ≤ ‖(i:ℂ)-(j:ℂ)‖+‖σ (gen q)*σ (aeval (gen q) g)‖ := norm_add_le ..
      _ ≤ H*t^(n+1)+t*((n:ℝ)*H*t^n) := by
        rw [norm_mul]
        exact add_le_add ((nat_gap hi hj).trans hh)
          (mul_le_mul hd (hb σ) (norm_nonneg _) (zero_le_one.trans ht))
      _ = _ := by
        change _ = (↑(n+1):ℝ)*H*t^(n+1)
        push_cast
        ring

def primary (q : ℂ) : ℚ⟮q⟯ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℚ⟮q⟯ ℂ
def mirror (q : ℂ) : ℚ⟮q⟯ →ₐ[ℚ] ℂ :=
  (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp (primary q)

theorem primary_eval (z : ℚ⟮q⟯) : primary q z = algebraMap ℚ⟮q⟯ ℂ z := rfl
theorem mirror_norm (z : ℚ⟮q⟯) : ‖mirror q z‖ = ‖primary q z‖ := Complex.norm_conj _

theorem distinct (hn : conj q ≠ q) : mirror q ≠ primary q := by
  intro he
  exact hn (DFunLike.congr_fun he (gen q))

theorem degree_two (hq : IsAlgebraic ℚ q) (hn : conj q ≠ q) :
    2 ≤ (minpoly ℚ q).natDegree := by
  let := adjoin.finiteDimensional hq.isIntegral
  rw [←emb_card hq]
  exact Fintype.one_lt_card_iff.mpr ⟨_,_,distinct hn⟩

theorem diameter (hx : x∈digits H q n) (hy : y∈digits H q n) :
    ‖x-y‖ ≤ (n:ℝ)*H*(max 1 ‖q‖)^n := by
  obtain ⟨g,_,hz,hb⟩ := difference_poly hx hy
  have hh := hb (primary q)
  rwa [primary_eval,hz,primary_eval,gen_map] at hh

end Height

end ComplexGap


end Directions.Critical
