module

public import Addenda.Asymptotics.Anti28Quadratic

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


namespace Frame
open Param

variable {ι : Type*} {p q : ι → V} {S : Finset ι} {F : V → ℝ}

structure Standard (p q : ι → V) (F : V → ℝ) extends Chart p q where
  outside : ∀ i, Outside (q i) ↔ F (p i) ≠ 0
  normalized : ∀ i, q i 0 ≠ 0 → q i 0 = 1

theorem standardize (hg : NoThree p) (hs : 4<S.card)
    (hf : Form 2 F) (hn : ∃ x, F x≠0) (hz : ∀ i∈S, F (p i)=0) :
    ∃ q, Nonempty (Standard p q F) := by
  obtain ⟨M,t,ht,hM⟩ := normal hg hs hf hn hz
  let a := fun i => M.symm (p i)
  let c := fun i => if a i 0 = 0 then 1 else (a i 0)⁻¹
  let q := fun i => c i • a i
  have hc (i : ι) : c i ≠ 0 := by
    unfold c
    split
    · exact one_ne_zero
    exact inv_ne_zero (by assumption)
  have he (i : ι) : M (q i) = c i • p i := by simp [q,a]
  refine ⟨q,⟨⟨⟨M,c,hc,he⟩,?_,?_⟩⟩⟩
  · intro i
    have hh := hM (q i)
    rw [he,hf.homogeneous] at hh
    constructor
    · intro ho hzero
      rw [hzero,mul_zero] at hh
      exact ho (sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left ht))
    intro hne he'
    rw [he',sub_self,mul_zero] at hh
    exact mul_ne_zero (pow_ne_zero _ (hc i)) hne hh
  intro i hi
  change c i * a i 0 = 1
  have hv : a i 0 ≠ 0 := fun h => hi (by simp [q,h])
  simp [c,hv]

theorem injective (hg : NoThree p) (hs : 3≤S.card) : Function.Injective p := by
  intro i j he
  by_contra hn
  have hc : 1<(S.erase i).card := by
    by_cases hi : i∈S
    · rw [card_erase_of_mem hi]; omega
    rw [erase_eq_of_notMem hi]
    omega
  obtain ⟨k,hk,hkj⟩ := exists_mem_ne hc j
  have h := hg k i j (mem_erase.mp hk).1 hkj hn
  exact h (by rw [he,tri.zero])

theorem Standard.params (h : Standard p q F) (hg : NoThree p)
    (hs : 4<S.card) (hz : ∀ i∈S, F (p i)=0) :
    ∃ (U : Finset ℝ) (j : ℝ → ι), S.card ≤ U.card+2 ∧
      ∀ s∈U, q (j s) = point s := by
  let W := S.filter fun i => q i 0 = 0
  have hg' := h.toChart.general hg
  have hw : W.card ≤ 2 := Plane.line_bound hg' (ContinuousLinearMap.proj 0)
    ⟨e₀,one_ne_zero⟩ (fun i hi => (mem_filter.mp hi).2)
  let R := S \ W
  let f := fun i => q i 1
  have he (i : ι) (hi : i∈R) : q i = point (f i) := by
    obtain ⟨his,hiw⟩ := mem_sdiff.mp hi
    have h₀ := h.normalized _ (fun ht => hiw (mem_filter.mpr ⟨his,ht⟩))
    have h₁ : ¬Outside (q i) := fun ht => (h.outside i).mp ht (hz i his)
    have h₂ : q i 0*q i 2 = q i 1*q i 1 := not_not.mp h₁
    rw [h₀,one_mul] at h₂
    funext j
    fin_cases j
    · exact h₀
    · rfl
    exact h₂
  have hin : Set.InjOn f ↑R := by
    intro i hi j hj he'
    apply injective hg' (S:=S) (by omega)
    rw [he _ hi,he _ hj,he']
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<S.card by omega)
  let j := fun t => if ht : t∈R.image f then (mem_image.mp ht).choose else i
  refine ⟨R.image f,j,?_,?_⟩
  · rw [card_image_of_injOn hin]
    unfold R
    rw [card_sdiff_of_subset (show W ⊆ S from filter_subset ..)]
    omega
  intro t ht
  have hh := (mem_image.mp ht).choose_spec
  simp only [j,dite_eq_left ht]
  rw [he _ hh.1,hh.2]

end Frame
end Directions.Anti

