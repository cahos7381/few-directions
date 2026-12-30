module

public import Addenda.Angles.AngleRayDichotomy

/-!
# Successive bisection forces a unique normalized angle table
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

def ladder (i : Fin (n+1)) : ℝ := if i=0 then 0 else 1/(2:ℝ)^i.val

theorem ladder_zero (n : ℕ) : ladder (0 : Fin (n+1))=0 := by simp [ladder]

theorem ladder_pos {i : Fin (n+1)} (hi : i≠0) : 0<ladder i := by
  rw [ladder,ite_eq_right hi]
  positivity

theorem ladder_normal (n : ℕ) : normalized 0 (ladder (n:=n)) := by
  refine ⟨ladder_zero n,fun i => ?_⟩
  by_cases hi : i=0
  · simp [hi,ladder_zero]
  have hv : i.val≠0 := by simpa using hi
  refine ⟨(ladder_pos hi).le,?_⟩
  rw [ladder,ite_eq_right hi,div_lt_one (by positivity)]
  exact one_lt_pow₀ (by norm_num) hv

theorem ladder_inj (n : ℕ) : Function.Injective (ladder (n:=n)) := by
  intro i j h
  by_cases hi : i=0
  · by_contra hh
    exact (ladder_pos (Ne.symm (hi ▸ hh : (0:Fin (n+1))≠j))).ne ((ladder_zero n).symm.trans
      (by rwa [←hi]))
  by_cases hj : j=0
  · exact False.elim ((ladder_pos hi).ne' (h.trans (by rw [hj,ladder_zero])))
  rw [ladder,ladder,ite_eq_right hi,ite_eq_right hj,one_div,one_div,_root_.inv_inj] at h
  exact Fin.ext ((pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective h)

theorem ladder_step (i : Fin n) :
    ladder i.succ+ladder i.succ=ladder i.castSucc+ladder (0:Fin (n+1))+
      ((if i.val=0 then 1 else 0:ℤ):ℝ) := by
  simp only [ladder,Fin.succ_ne_zero,ite_false,ite_true,Fin.val_succ,Fin.val_castSucc]
  by_cases he : i.val=0
  · have ht : i.castSucc=0 := Fin.ext he
    norm_num [he,ht]
  have ht : i.castSucc≠0 := fun he' => he (congrArg Fin.val he')
  simp only [ite_eq_right he,ite_eq_right ht,Int.cast_zero,add_zero,pow_succ]
  field_simp
  ring

theorem ladder_fixed (n : ℕ) : ¬mobile 0 (ladder (n:=n)) := by
  rintro ⟨g,hg,h,hn⟩
  apply hn
  ext i
  induction i using Fin.induction with
  | zero => rw [hg.1,ladder_zero]
  | succ i ih =>
    let t : ℤ := if i.val=0 then 1 else 0
    have ht : |t|≤2 := by unfold t;split <;> decide
    have he := ladder_step i
    have h₁ := (h i.succ i.succ i.castSucc 0 t ht).mp he.le
    have h₂ := mt (h.lt i.succ i.succ i.castSucc 0 t ht).mpr he.not_lt
    change _ = _ + (t:ℝ) at he
    rw [hg.1,ih] at h₁ h₂
    rw [ladder_zero] at he
    linarith

theorem ladder_min {N : ℕ} {z : Fin (n+1) → ℤ} (hN : 0<N)
    (he : ladder=fractions N z) : 2^n≤N := by
  by_cases hn : n=0
  · rw [hn,pow_zero];omega
  have hl : Fin.last n≠0 := fun h => hn (by simpa using congrArg Fin.val h)
  have hv := congrFun he (Fin.last n)
  rw [ladder,ite_eq_right hl,Fin.val_last,fractions,div_eq_div_iff
    (by positivity) (by positivity),one_mul] at hv
  have hz : 0<(z (Fin.last n):ℝ) := by
    have hh : 0<(N:ℝ) := by exact_mod_cast hN
    rw [hv] at hh
    exact (mul_pos_iff_of_pos_right (by positivity)).mp hh
  have ht : 1≤(z (Fin.last n):ℝ) := by exact_mod_cast (Int.cast_pos.mp hz)
  have hh : (2:ℝ)^n≤N := by rw [hv];exact le_mul_of_one_le_left (by positivity) ht
  exact_mod_cast hh

theorem ladder_least (n : ℕ) :
    IsLeast (meshes 0 (ladder (n:=n))) (2^n) := by
  have hf := ladder_normal n
  have hh := ladder_fixed n
  constructor
  · obtain ⟨N,hN,hb,z,he⟩ := fixed hf hh
    simp only [tinyCost,Fintype.card_fin,Nat.add_sub_cancel] at hb
    rw [←le_antisymm hb (ladder_min hN he)]
    exact ⟨hN,z,he ▸ hf,by rw [←he];exact fun _ _ _ _ => Iff.rfl⟩
  rintro N ⟨hN,z,hg,h⟩
  have he : ladder=fractions N z := by_contra fun hn => hh
    ⟨_,hg,(ordered.iff_compare hf hg).mp h,Ne.symm hn⟩
  exact ladder_min hN he

end AngleRay

end Directions
