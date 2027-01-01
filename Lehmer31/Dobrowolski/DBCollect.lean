/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Dobrowolski.DBEnergy
public import Lehmer31.Dobrowolski.DBLower

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap.Dob

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {ι : Type*} {q x y z : ℂ} {n m i j : ℕ}

variable {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
variable {α β : L} {p k T : ℕ}

def height (α : L) : ℝ := ∑ σ : L →ₐ[ℚ] ℂ, Real.log (scale (σ α))

theorem height_nonneg (α : L) : 0 ≤ height α :=
  sum_nonneg fun _ _ => Real.log_nonneg (scale_one _)

theorem height_power (α : L) (n : ℕ) :
    height (α^n) = (n:ℝ)*height α := by
  unfold height
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [←Real.log_pow,scale,scale,map_pow,norm_pow,
    max_pow_of_nonneg zero_le_one (norm_nonneg _) _,one_pow]

theorem height_gen {q : ℂ} (hi : IsIntegral ℤ q)
    [FiniteDimensional ℚ ℚ⟮q⟯] :
    height (AdjoinSimple.gen ℚ q)=Real.log (mass q) := by
  rw [mass_eq hi,Real.log_prod]
  · rfl
  exact fun _ _ => (scale_pos _).ne'

theorem collect (α : L) (I : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ m∈I, 0 ≤ w m) (hin : Function.Injective (fun k : ℕ => α^k))
    (hg : ∀ m∈I, Good α m)
    {d t : ℝ} (hd : (Module.finrank ℚ L:ℝ)=d) (ht : ∑ m∈I, w m=t) (hp : 0<t) :
    (∑ m∈I, ∑ n∈I, w m*w n*block α m n) ≤
    2*(d*t)*((∑ m∈I, w m*m)*height α) + d*t + (d*∑ m∈I,(w m)^2)*Real.log (d*t) := by
  let g := fun x : I × (L →ₐ[ℚ] ℂ) => w x.1
  let z := fun x : I × (L →ₐ[ℚ] ℂ) => x.2 (α^(x.1:ℕ))
  have hdz : 0<d := by rw [←hd];exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L)
  have hz : Function.Injective z := by
    rintro ⟨⟨m,hm⟩,σ⟩ ⟨⟨n,hn⟩,τ⟩ he
    have he' := (hg m hm).exponent_eq (hg n hn) hin σ τ he
    subst n
    have hσ := (hg m hm).embeddings (show σ (α^m)=τ (α^m) from he)
    subst τ
    rfl
  have hu : ∑ x, g x=d*t := by
    simp only [g,Fintype.sum_prod_type,sum_const,card_univ,AlgHom.card,nsmul_eq_mul,hd,
      ←mul_sum,sum_coe_sort,ht]
  have hv := energy g (fun x => hw _ x.1.property) z hz (mul_pos hdz hp) hu
  have hs : (∑ x, (g x)^2) = d*∑ m∈I,(w m)^2 := by
    simp only [g,Fintype.sum_prod_type,sum_const,card_univ,AlgHom.card,nsmul_eq_mul,hd,
      ←mul_sum]
    rw [sum_coe_sort I (fun i => (w i)^2)]
  have hm : (∑ x, g x * Real.log (scale (z x)))=(∑ m∈I, w m*m)*height α := by
    rw [Fintype.sum_prod_type,sum_mul,←sum_coe_sort I]
    apply sum_congr rfl
    intro i _
    change (∑ σ : L →ₐ[ℚ] ℂ, w i * Real.log (scale (σ (α^(i:ℕ))))) = _
    rw [←mul_sum,mul_assoc,←height_power]
    rfl
  rw [hs,hm] at hv
  apply le_trans _ hv
  apply le_of_eq
  rw [←sum_coe_sort,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.sum_prod_type]
  rw [←sum_coe_sort,sum_comm (s:=univ) (t:=univ)]
  apply sum_congr rfl
  intro j _
  unfold block
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_sum _ _ _

end ComplexGap.Dob


end Directions.Critical
