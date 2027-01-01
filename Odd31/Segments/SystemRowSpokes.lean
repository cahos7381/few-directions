/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemRowContact

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Realizing every required nonhorizontal direction from an extreme point. -/

namespace System

namespace Rows

open Complex

variable {P : Finset ℂ} {x y k l s : ℝ} {r m n i : ℕ} {u v z : ℂ}

theorem decode (hn : u ≠ z) (hc : color (u,z) = code (spoke x)) :
    u.im ≠ z.im ∧ z.re = u.re+(z.im-u.im)*x := by
  change code (z-u) = code (spoke x) at hc
  rw [code_eq_iff_det (sub_ne_zero.mpr hn.symm) (spoke_ne _)] at hc
  simp only [det,spoke,sub_re,sub_im,mul_one] at hc
  constructor
  · intro hh
    apply hn
    rw [hh,sub_self,zero_mul] at hc
    exact Complex.ext (by linarith) hh
  linarith

theorem from_top (hu : spoke 0 ∈ rowModel r m n) (hx : 2*x ≤ s) (hk : 1 ≤ k)
    (hz : top x k ∈ rowModel r m n) :
    Represents (rowModel r m n) (Choice s (rowModel r m n)) (code (spoke x)) := by
  have hn : spoke 0 ≠ top x k := by
    intro he
    have := congrArg Complex.im he
    simp [spoke,top] at this
    linarith
  obtain ⟨z,hp,hc⟩ := shorten hu hz hn
  have he : top x k - spoke 0 = (-k) • spoke x := by
    apply Complex.ext <;> simp [top,spoke]
  change color (spoke 0,z) = code (top x k - spoke 0) at hc
  rw [he,code_smul _ (by linarith : -k ≠ 0)] at hc
  obtain ⟨h₁,h₂⟩ := decode hp.2.2.1 hc
  change 1 ≠ z.im at h₁
  have hm : z.im ≤ 0 := by
    rcases levels (z:=z) hp.2.1 with h|h|⟨a,_,rfl⟩
    · linarith
    · exact (h₁ h.symm).elim
    exact le_rfl
  refine ⟨_,hp,⟨hp.2.1,Or.inl ⟨x,1-z.im,by linarith,hx,?_⟩⟩,hc⟩
  refine Prod.ext rfl ?_
  simp [spoke] at h₂
  apply Complex.ext <;> simp [top]
  linarith

theorem from_bottom (hv : -spoke s ∈ rowModel r m n) (hy : s ≤ 2*y) (hl : 1 ≤ l)
    (hz : bottom s y l ∈ rowModel r m n) :
    Represents (rowModel r m n) (Choice s (rowModel r m n)) (code (spoke y)) := by
  have hn : -spoke s ≠ bottom s y l := by
    intro he
    have := congrArg Complex.im he
    simp [spoke,bottom] at this
    linarith
  obtain ⟨z,hp,hc⟩ := shorten hv hz hn
  have he : bottom s y l - -spoke s = l • spoke y := by
    apply Complex.ext <;> simp [bottom,spoke]
  change color (-spoke s,z) = code (bottom s y l - -spoke s) at hc
  rw [he,code_smul _ (by linarith : l ≠ 0)] at hc
  obtain ⟨h₁,h₂⟩ := decode hp.2.2.1 hc
  change (-1:ℝ) ≠ z.im at h₁
  have hm : 0 ≤ z.im := by
    rcases levels (z:=z) hp.2.1 with h|h|⟨a,_,rfl⟩
    · exact (h₁ h.symm).elim
    · linarith
    exact le_rfl
  refine ⟨_,hp,⟨hp.2.1,Or.inr ⟨y,z.im+1,by linarith,hy,?_⟩⟩,hc⟩
  refine Prod.ext rfl ?_
  simp [spoke] at h₂
  apply Complex.ext <;> simp [bottom]
  linarith

theorem upper_mem (m n : ℕ) (hi : i < r) :
    spoke i ∈ rowModel r m n :=
  outer_mem _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)

theorem represent (hr : 2 ≤ r) (m n : ℕ) (x : ℝ) (hx : x ∈ angles (rowModel r m n)) :
    Represents (rowModel r m n) (Choice ((r:ℝ)-1) (rowModel r m n)) (code (spoke x)) := by
  have hu : spoke 0 ∈ rowModel r m n := by simpa using upper_mem m n (show 0<r by omega)
  have hh : ((r-1:ℕ):ℝ) = (r:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hv : -spoke ((r:ℝ)-1) ∈ rowModel r m n := by
    rw [←hh]
    exact neg_doubled (upper_mem m n (show r-1<r by omega))
  have hs : 1 ≤ (r:ℝ)-1 := by
    have : (2:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rcases mem_union.mp (row_angles _ _ _ hx) with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hi' := mem_range.mp hi
    rcases le_total i (r-1) with he|he
    · have he' : (i:ℝ) ≤ (r:ℝ)-1 := by rw [←hh];exact_mod_cast he
      apply from_top hu (by linarith) (le_of_lt one_lt_two)
      rw [show top ((i:ℝ)/2) 2 = -spoke i by
        apply Complex.ext <;> simp [top,spoke] <;> ring]
      exact neg_doubled (upper_mem m n (by omega))
    have he' : (r:ℝ)-1 ≤ i := by rw [←hh];exact_mod_cast he
    apply from_bottom hv (by linarith) (le_of_lt one_lt_two)
    rw [show bottom ((r:ℝ)-1) ((i:ℝ)/2) 2 = spoke (i-(r-1):ℕ) by
      rw [Nat.cast_sub he,hh]
      apply Complex.ext <;> simp [bottom,spoke] <;> ring]
    exact upper_mem m n (by omega)
  rcases mem_union.mp h with h|h
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have := Pos.halves _ _ _ ha
    apply from_top hu (by linarith) (le_refl _)
    rw [show top (-a) 1 = X a by apply Complex.ext <;> simp [top,X]]
    exact X_mem _ (Or.inr (Or.inl ha))
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  have := Pos.halves _ _ _ ha
  apply from_bottom hv (by linarith) (le_refl _)
  rw [show bottom ((r:ℝ)-1) ((r:ℝ)-1+a) 1 = X a by
    apply Complex.ext <;> simp [bottom,X]
    ring]
  exact X_mem _ (Or.inr (Or.inl ha))

end Rows

end System


end Directions.Critical
