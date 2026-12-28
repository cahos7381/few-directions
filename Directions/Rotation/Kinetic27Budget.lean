module

public import Directions.Rotation.Kinetic27Splice

/-!
# The cost of a complete sweep
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {M : Motion} {A B x y a b e W δ : ℝ}

theorem EndpointCost.no_deficit (h : EndpointCost M A B W) (he : 0 < e)
    (hab : A ≤ B) (hf : ∀ x ∈ Icc (0:ℝ) 1, ∃ f, Reach M b e A B x f)
    (hg : ∀ y ∈ Icc (0:ℝ) 1, ∃ g, Return M b e A B y g) : ¬Deficit M A B b e W := by
  intro hd
  obtain ⟨n,hn⟩ := exists_nat_gt (1/e)
  have hn' : 0 < (n:ℝ) := (by positivity : (0:ℝ) < 1/e).trans hn
  have hn'' : 1/(n:ℝ) < e := (div_lt_iff₀ hn').mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ he).mp hn)
  let r (i : ℕ) := (i:ℝ)/n
  have hr (i : ℕ) (hi : i ≤ n) : r i ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (by positivity) hn'.le,?_⟩
    exact (div_le_one hn').mpr (by exact_mod_cast hi)
  have ht (i : ℕ) (hi : i ≤ n) : ∀ f, Reach M b e A B (r i) f → f B < 1-r i := by
    induction i with
    | zero =>
      intro f hf
      have h₁ := (hf.2.2.1 B).2
      have h₂ := h.forward_gap hd he hab hf
      simp only [r,Nat.cast_zero,zero_div,zero_add,sub_zero] at h₂ ⊢
      rw [abs_of_nonpos (sub_nonpos.mpr h₁)] at h₂
      linarith
    | succ i ih =>
      intro p hp
      have hi' := (Nat.le_succ i).trans hi
      obtain ⟨f,hf'⟩ := hf _ (hr i hi')
      obtain ⟨g,hg'⟩ := hg (1-r i) ⟨sub_nonneg.mpr (hr i hi').2,
        sub_le_self _ (hr i hi').1⟩
      refine h.propagate hd he hab hf' hg' hp ?_ (ih hi' f hf')
      unfold r
      rw [Nat.cast_succ,← sub_div,add_sub_cancel_left,abs_of_pos (by positivity : (0:ℝ) < 1/n)]
      exact hn''.le
  obtain ⟨f,hf'⟩ := hf _ (hr n le_rfl)
  have h₁ := ht n le_rfl f hf'
  rw [show r n = 1 from div_self hn'.ne',sub_self] at h₁
  exact h₁.not_ge (hf'.2.2.1 _).1

theorem Regular.budget (hr : Regular M a b) (ha : 0 < a) (hb : 0 < b)
    (hab : A < B) (h : EndpointCost M A B W) :
    1 ≤ b*(M.clock B-M.clock A)+W := by
  by_contra! hu
  let δ := (1-(b*(M.clock B-M.clock A)+W))/(4*(a+2))
  have hd : 0 < δ := div_pos (sub_pos.mpr hu) (by positivity)
  have he : 0 < (a+2)*δ := by positivity
  apply h.no_deficit he hab.le (fun _ => hr.travel ha hb hd hab)
    (fun _ => hr.backward ha hb hd hab)
  have hm : δ * (4*(a+2)) = 1-(b*(M.clock B-M.clock A)+W) :=
    div_mul_cancel₀ _ (by positivity : 4*(a+2) ≠ 0)
  unfold Deficit
  linarith only [hm,he]

end Directions.Kinetic
