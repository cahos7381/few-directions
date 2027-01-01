/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Growth.CGKhovLead
public import Toric31.Boundary.IsoFinite

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The degree in a free lattice is the ambient rank for generating sets. -/

namespace ComplexGap

namespace Lattice

open scoped Pointwise Topology

variable {d : ℕ} {B : Finset (Grid d)}

theorem growth_cap (B : Finset (Grid d)) :
    ∃ C : ℕ, ∀ n : ℕ, 0<n → (n • B).card ≤ (C*n)^d := by
  let C := B.sup (fun b => univ.sup (fun i => (b i).natAbs))
  have hcap (n : ℕ) (x : Grid d) (hx : x∈n • B) (i : Fin d) : (x i).natAbs ≤ C*n := by
    induction n generalizing x with
    | zero =>
      rw [zero_smul,Finset.mem_zero] at hx
      simp [hx]
    | succ n ih =>
      rw [succ_nsmul] at hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
      rw [Nat.mul_succ]
      apply (Int.natAbs_add_le _ _).trans
      exact Nat.add_le_add (ih _ ha) ((le_sup (f:=fun i => (b i).natAbs) (mem_univ i)).trans
        (le_sup (f:=fun b => univ.sup (fun i => (b i).natAbs)) hb))
  refine ⟨2*C+1,fun n hn => ?_⟩
  let D := (↑(C*n):ℤ)
  have hi : n • B ⊆ Fintype.piFinset (fun _ : Fin d => Icc (-D) D) := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have he : |x i|≤D := by rw [←Int.natCast_natAbs];exact Int.ofNat_le.mpr (hcap n x hx i)
    exact mem_Icc.mpr (abs_le.mp he)
  apply (card_le_card hi).trans
  rw [Fintype.card_piFinset_const,Int.card_Icc]
  apply Nat.pow_le_pow_left
  dsimp [D]
  rw [add_mul,mul_assoc,one_mul]
  omega

theorem growth_floor (hd : 0<d) (h₀ : 0∈B)
    (hgen : AddSubgroup.closure (B : Set (Grid d))=⊤) :
    ∃ m : ℕ,0<m ∧ ∀ n : ℕ,n^d ≤ ((m*n) • B).card := by
  obtain ⟨t,v,_,hv⟩ := shift_into h₀ hgen (cube d)
  let m := t+1
  have hs : cube d+{v} ⊆ m • B :=
    hv.trans (nsmul_subset_nsmul (Subset.refl _) h₀ (Nat.le_succ t))
  have hl (n : ℕ) : (n:ℝ)≤root d (((m*n) • B).card:ℝ) := by
    induction n with
    | zero => rw [Nat.cast_zero];exact root_nonneg _ (by positivity)
    | succ n ih =>
      let X := (m*n) • B
      have hx : X.Nonempty := ⟨0,zero_mem_nsmul h₀⟩
      have hy : (0:Finset (Grid d)).Nonempty := ⟨0,mem_zero.mpr rfl⟩
      have h := brunn_minkowski hd hx hy
      rw [add_zero,card_zero,Nat.cast_one] at h
      have hc : X + cube d + {v} ⊆ (m*(n+1)) • B := by
        rw [Nat.mul_succ,add_nsmul,add_assoc]
        exact add_subset_add (Subset.refl _) hs
      have hi := card_le_card hc
      rw [card_add_singleton] at hi
      rw [Nat.cast_succ]
      apply le_trans _ (h.trans (root_mono _ (by positivity) (Nat.cast_le.mpr hi)))
      exact add_le_add ih ((le_root hd zero_le_one zero_le_one).mpr (by simp))
  refine ⟨m,Nat.succ_pos _,fun n => ?_⟩
  exact_mod_cast (le_root hd (by positivity) (by positivity)).mp (hl n)

theorem growth (hd : 0<d) (h₀ : 0∈B)
    (hgen : AddSubgroup.closure (B : Set (Grid d))=⊤) :
    ∃ κ : ℝ, 0<κ ∧ Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 κ) := by
  apply Khovanskii.fixed_degree (u:=fun n => (n • B).card)
  · exact fun _ => card_pos.mpr ⟨0,zero_mem_nsmul h₀⟩
  · exact khovanskii_add ℝ B
  · exact growth_cap B
  · exact growth_floor hd h₀ hgen

end Lattice

end ComplexGap

end Directions.Critical
