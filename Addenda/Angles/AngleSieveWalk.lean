module

public import Addenda.Angles.AngleSieveLowest

/-!
# A finite family of distinct values on a single coordinate
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
open AngleGrid AngleRay
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
variable {h H T L : ℕ} {c : ℤ} {φ : Form ι}

def walk (z v : ι → ℤ) (m : ℕ) := z+(m:ℤ) • v

theorem walk_grid (hz : onGrid a f M z) (hv : weakGrid a f N v) (m : ℕ) :
    onGrid a f (M+m*N) (walk z v m) := by
  induction m with
  | zero => simpa [walk]
  | succ m ih =>
    have he : walk z v (m+1)=walk z v m+v := by simp [walk,add_smul,add_assoc]
    rw [Nat.succ_mul,←Nat.add_assoc,he]
    exact ih.combine hv

theorem walk_inj (hm : 0<M) (hi : chord M N z v i≠0) :
    Function.Injective fun m : ℕ => fractions (M+m*N) (walk z v m) i := by
  intro x y he
  change fractions _ _ _=fractions _ _ _ at he
  rw [fractions,fractions,div_eq_div_iff (by positivity) (by positivity)] at he
  have hh : walk z v x i*((M+y*N:ℕ):ℤ)=walk z v y i*((M+x*N:ℕ):ℤ) := by exact_mod_cast he
  have hu : ((x:ℤ)-y)*chord M N z v i=0 := by
    simp only [walk,chord,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Nat.cast_add,
      Nat.cast_mul] at hh ⊢
    linarith
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right hi)

def lowValues (b : ℕ) : Finset ℝ :=
  (range b ×ˢ range b).image (fun p => (p.2:ℝ)/((p.1:ℝ)+1))

theorem low_card (b : ℕ) : (lowValues b).card≤b*b :=
  card_image_le.trans (by rw [card_product,card_range])

theorem low_mem (hz : onGrid a f M z) (hf : normalized a f) (hb : M≤b) (i : ι) :
    fractions M z i∈lowValues b := by
  have hn : 0<(M:ℝ) := by exact_mod_cast hz.1
  obtain ⟨h₁,h₂⟩ := (hz.normal hf).2 i
  rw [fractions,div_lt_one hn] at h₂
  rw [fractions,le_div_iff₀ hn,zero_mul] at h₁
  have hp : 0≤z i := by exact_mod_cast h₁
  have hl : z i<M := by exact_mod_cast h₂
  have hm := hz.1
  refine mem_image.mpr ⟨(M-1,(z i).toNat),mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
  simp only [fractions,←Nat.cast_succ,show (M-1).succ=M by omega]
  rw [←Int.cast_natCast,Int.toNat_of_nonneg hp]

end AngleSieve

end Directions
