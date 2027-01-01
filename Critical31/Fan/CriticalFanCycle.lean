/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Fan.OrderedFan
public import Critical31.Geometry.CriticalPartition

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Extending a linearly ordered half-fan to a cyclic order on all integer indices. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

structure HalfFan (P : Finset ℂ) where
  s : ℕ
  v : ℕ → ℂ
  ne : ∀ i < s, v i ≠ 0
  order : ∀ i j : ℕ, i < j → j < s → 0 < det (v i) (v j)
  live : ∀ i < s, (radii P (v i)).Nonempty
  cover : ∀ z ∈ P, z ≠ 0 → ∃ i < s, ∃ a : ℝ, z = a • v i

namespace HalfFan

variable (H : HalfFan P)

theorem two (h : Critical P) : 2 ≤ H.s := by
  by_contra! hh
  apply h.noncol
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨0,H.v 0,?_⟩
  intro z hz
  by_cases he : z = 0
  · exact ⟨0,by simp [he]⟩
  obtain ⟨i,hi,a,ha⟩ := H.cover _ hz he
  rw [show i = 0 by omega] at ha
  exact ⟨a,by simpa using ha⟩

def cycle (i : ℤ) :=
  if Even (i/H.s) then H.v (i%H.s).toNat else -H.v (i%H.s).toNat

theorem cycle_first (hi : i < H.s) : H.cycle i = H.v i := by
  have hi' := Int.ofNat_lt.mpr hi
  simp [cycle,Int.ediv_eq_zero_of_lt (Int.natCast_nonneg i) hi',
    Int.emod_eq_of_lt (Int.natCast_nonneg i) hi']

theorem div_succ (hs : 0 < H.s) (i : ℤ) : (i+H.s)/H.s = i/H.s + 1 := by
  have hs' : (0:ℤ) < H.s := by exact_mod_cast hs
  rw [Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self hs'.ne']

theorem cycle_turn (hs : 0 < H.s) (i : ℤ) : H.cycle (i+H.s) = -H.cycle i := by
  have he : (i+H.s)%H.s = i%H.s := by
    rw [Int.emod_def,H.div_succ hs,Int.emod_def]
    ring
  rw [cycle,cycle,H.div_succ hs,he]
  simp only [Int.even_add_one,ite_not]
  split <;> simp

theorem cycle_lt (hs : 0 < H.s) (i : ℤ) : (i%H.s).toNat < H.s := by
  have hs' : (0:ℤ) < H.s := by exact_mod_cast hs
  exact (Int.toNat_lt (Int.emod_nonneg i hs'.ne')).mpr (Int.emod_lt_of_pos i hs')

theorem cycle_ne (hs : 0 < H.s) (i : ℤ) : H.cycle i ≠ 0 := by
  have hh := H.ne _ (H.cycle_lt hs i)
  unfold cycle
  split
  · exact hh
  exact neg_ne_zero.mpr hh

theorem cycle_live (ho : Balanced P 0) (hs : 0 < H.s) (i : ℤ) :
    (radii P (H.cycle i)).Nonempty := by
  have hh := H.live _ (H.cycle_lt hs i)
  unfold cycle
  split
  · exact hh
  rw [←card_pos,radii_balance ho (H.ne _ (H.cycle_lt hs i)),card_pos]
  exact hh

theorem cycle_order (hs : 0 < H.s) (i j : ℤ) (hl : i < j) (hu : j < i+H.s) :
    0 < det (H.cycle i) (H.cycle j) := by
  have hs' : (0:ℤ) < H.s := by exact_mod_cast hs
  have h₁ := Int.ediv_le_ediv hs' hl.le
  have h₂ := Int.ediv_le_ediv hs' hu.le
  rw [H.div_succ hs] at h₂
  have hi := Int.emod_nonneg i hs'.ne'
  have hj := Int.emod_nonneg j hs'.ne'
  rcases h₁.eq_or_lt with he|he
  · have hl' : i%H.s < j%H.s := by rw [Int.emod_def,Int.emod_def,he];omega
    have hh := H.order _ _ (show (i%H.s).toNat < (j%H.s).toNat by omega) (H.cycle_lt hs j)
    rw [cycle,cycle,he]
    split
    · exact hh
    simpa [det] using hh
  have he' : j/H.s = i/H.s+1 := by omega
  have hl' : j%H.s < i%H.s := by
    rw [Int.emod_def,Int.emod_def,he',mul_add,mul_one]
    omega
  have hh := H.order _ _ (show (j%H.s).toNat < (i%H.s).toNat by omega) (H.cycle_lt hs i)
  rw [cycle,cycle,he']
  simp only [Int.even_add_one,ite_not]
  unfold det at *
  split_ifs <;> simp only [neg_im,neg_re] <;> linarith

theorem cycle_cover (hz : z ∈ P) (hne : z ≠ 0) :
    ∃ i : ℤ, ∃ a ∈ radii P (H.cycle i), z = a • H.cycle i := by
  obtain ⟨i,hi,a,he⟩ := H.cover _ hz hne
  have hn : a ≠ 0 := fun h => hne (by simp [he,h])
  rcases hn.lt_or_gt with hl|hl
  · refine ⟨(i:ℤ)+H.s,-a,?_⟩
    rw [H.cycle_turn (by omega),H.cycle_first hi,mem_radii (neg_ne_zero.mpr (H.ne _ hi)),
      neg_smul,smul_neg,neg_neg,←he]
    exact ⟨⟨neg_pos.mpr hl,hz⟩,rfl⟩
  refine ⟨i,a,?_⟩
  rw [H.cycle_first hi,mem_radii (H.ne _ hi),←he]
  exact ⟨⟨hl,hz⟩,rfl⟩

end HalfFan

end Directions.Critical
