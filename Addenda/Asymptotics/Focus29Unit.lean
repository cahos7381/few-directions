module

public import Addenda.Asymptotics.Focus29Robust

/-!
# Unit set by the largest nearby gap

Either the unit still controls all gaps up to the enlarged radius, or
we can add one term of significantly larger magnitude.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Steps Burst

variable {S U V : Finset ℝ} {μ d e a b : ℝ} {s : ℝ → ℝ}
    {H W C A L R M K i j : ℕ}


variable {r J : ℕ}

def delta (S : Finset ℝ) (i : ℕ) := dir S (i+1)-dir S i

theorem delta_pos (h : i+1 < S.card) : 0 < delta S i := by
  apply sub_pos.mpr
  apply (dir_mono (Nat.le_succ _) h).lt_of_ne
  intro he
  have hh := (dir_spec h).2
  rw [← he,(dir_spec (Nat.lt_of_succ_lt h)).2] at hh
  omega

theorem unit_exists (hd : d ∈ S) (hS : 2 ≤ S.card) (hH : 0 < H) :
    ∃ μ : ℝ, 0 < μ ∧ Visible S H μ d ∧ ∀ i, Index S H d i → gap S μ i ≤ 1 := by
  let U := (range S.card).filter (Index S H d)
  have hu : U.Nonempty := by
    have hh := rank_lt hd
    by_cases he : 0 < rank S d
    · exact ⟨rank S d-1,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega,by omega⟩⟩
    exact ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),hS,by omega,by omega⟩⟩
  obtain ⟨i,hi,hmax⟩ := U.exists_max_image (delta S) hu
  have hx := (mem_filter.mp hi).2
  have hh := delta_pos hx.1
  refine ⟨(delta S i)⁻¹,inv_pos.mpr hh,⟨i,hx,(inv_mul_cancel₀ hh.ne').symm.le⟩,?_⟩
  intro j hj
  have hg := hmax j (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_of_succ_lt hj.1),hj⟩)
  exact (inv_mul_le_iff₀ hh).mpr (by rw [mul_one]; exact hg)

def Good (S : Finset ℝ) (d : ℝ) (r L H K : ℕ) : Prop :=
  ∃ p : Fin r → ℕ, (∀ j, Index S H d (p j)) ∧ Robust (fun j => delta S (p j)) L K

theorem stable_or_good (hd : d ∈ S) (hg : Good S d r L H K) (hm : 0 < μ)
    (hv : Visible S H μ d) (ha : ∀ i, Index S H d i → gap S μ i ≤ 1)
    (hH : H ≤ W) (hk : K ≤ J) (hj : 2 ≤ J) (hK : (r+1)*L*factor r L*A ≤ J)
    (hf : ¬Good S d (r+1) L W J) :
    Steady S H (factor r L) W μ d ∧ ¬Found S μ d (r+1) L W A := by
  obtain ⟨p,hp,hr⟩ := hg
  have hg₁ : ∀ i, Index S W d i → gap S μ i ≤ factor r L := by
    intro i hi
    by_contra! ht
    have hh : Robust (fun j => gap S μ (p j)) L K :=
      (Robust.scale_iff hm).mpr hr
    have h₁ (j) : |gap S μ (p j)| ≤ 1 := by
      rw [abs_of_pos (show 0 < gap S μ (p j) from mul_pos hm (delta_pos (hp j).1))]
      exact ha _ (hp j)
    apply hf
    refine ⟨Fin.cons i p,?_,(Robust.scale_iff hm).mp ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact hi
      | succ j =>
        rw [Fin.cons_succ]
        obtain ⟨h₁,h₂,h₃⟩ := hp j
        exact ⟨h₁,by omega,by omega⟩
    convert hh.enlarge h₁ hk hj ht using 1
    funext j
    cases j using Fin.cases <;> simp [gap,delta]
  refine ⟨⟨hd,hm,hv,hg₁⟩,?_⟩
  rintro ⟨u,hu,h⟩
  apply hf
  refine ⟨u,hu,(Robust.scale_iff hm).mp (from_free h (C:=factor r L) ?_ hK)⟩
  intro i
  rw [abs_of_pos (show 0 < μ * delta S (u i) from mul_pos hm (delta_pos (hu i).1))]
  exact hg₁ _ (hu i)

end Directions.BandGap.Escape28.Clock.Focus
