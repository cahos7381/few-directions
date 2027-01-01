/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalRatio

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Geometric lists forced by saturated quotients. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

structure Geometric (E : Finset ℝ) (q : ℝ) : Prop where
  grow : 1 < q
  pos : ∀ x ∈ E, 0 < x
  step : ∀ i : ℕ, i+1 < E.card → value E (i+1) = q * value E i

variable {q : ℝ}

namespace Geometric

theorem next (h : Geometric E q) (hx : x ∈ E) (hy : y ∈ E) (hr : idx E y = idx E x + 1) :
    y = q * x := by
  have hl := idx_lt hy
  rw [hr] at hl
  have he := h.step _ hl
  rw [←hr,idx_value hy,idx_value hx] at he
  exact he

theorem jump (h : Geometric E q) (hi : i+n < E.card) :
    value E (i+n) = q^n * value E i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←add_assoc] at hi ⊢
    rw [h.step (i+n) hi,ih (by omega),pow_succ]
    ring

end Geometric

namespace Saturated

theorem diagonal (h : Saturated E F V) (hi : i+1 < E.card) (hj : j+1 < F.card) :
    value E (i+1) / value E i = value F (j+1) / value F j := by
  have hi' : i < E.card := by omega
  have hj' : j < F.card := by omega
  have he := idx_inj (h.hit _ (value_mem hi') _ (value_mem hj'))
    (h.hit _ (value_mem hi) _ (value_mem hj)) (by have := h.rank' hi' hj'; have := h.rank' hi hj; omega)
  rw [div_eq_div_iff (h.positive _ (value_mem hj')).ne' (h.positive _ (value_mem hj)).ne'] at he
  rw [div_eq_div_iff (h.pos _ (value_mem hi')).ne' (h.positive _ (value_mem hj')).ne']
  exact he.symm.trans (mul_comm ..)

theorem grow_den (h : Saturated E F V) (he : 1 < E.card) :
    Geometric F (value E 1 / value E 0) := by
  have hm := h.pos _ (value_mem (show 0 < E.card by omega))
  refine ⟨(one_lt_div hm).mpr (value_lt (by decide) he),h.positive,fun i hi => ?_⟩
  rw [h.diagonal (i:=0) he hi,div_mul_cancel₀ _ (h.positive _ (value_mem (show i < F.card by omega))).ne']

theorem grow_num (h : Saturated E F V) (hf : 1 < F.card) (qf : Geometric F q) :
    Geometric E q := by
  refine ⟨qf.grow,h.pos,fun i hi => ?_⟩
  have he := h.diagonal hi (j:=0) hf
  rw [qf.step _ hf,mul_div_cancel_right₀ _ (h.positive _ (value_mem
    (show 0 < F.card by omega))).ne'] at he
  exact (div_eq_iff (h.pos _ (value_mem (show i < E.card by omega))).ne').mp he

theorem grow_all (h : Saturated E F V) (qe : Geometric E q) (qf : Geometric F q) :
    Geometric V q := by
  refine ⟨qe.grow,fun _ hz => h.pos_all hz,fun i hi => ?_⟩
  have hi' : i < V.card := by omega
  obtain ⟨x,hx,y,hy,he⟩ := h.repr (value_mem hi')
  have hr := value_idx hi'
  rw [he,h.rank hx hy] at hr
  rw [he]
  by_cases hk : idx E x + 1 < E.card
  · have hi'' := qe.step _ hk
    rw [idx_value hx] at hi''
    rw [←mul_div_assoc,←hi'']
    apply idx_inj (value_mem hi) (h.hit _ (value_mem hk) y hy)
    rw [value_idx hi,h.rank (value_mem hk) hy,value_idx hk]
    omega
  have hn := idx_add hy
  have := h.full
  have hm : 0 < idx F y := by omega
  let j := idx F y - 1
  have hj : j+1 = idx F y := by unfold j;omega
  have hj' : j+1 < F.card := hj ▸ idx_lt hy
  have hj'' : j < F.card := by omega
  have hv := qf.step j hj'
  rw [hj,idx_value hy] at hv
  have h₂ : q * (x/y) = x / value F j := by
    rw [hv,←mul_div_assoc,mul_div_mul_left _ _ (lt_trans zero_lt_one qf.grow).ne']
  rw [h₂]
  apply idx_inj (value_mem hi) (h.hit _ hx _ (value_mem hj''))
  have hm' := idx_add (value_mem hj'')
  rw [value_idx hj''] at hm'
  rw [value_idx hi,h.rank hx (value_mem hj'')]
  omega

theorem geometric (h : Saturated E F V) (he : 1 < E.card) (hf : 1 < F.card) :
    ∃ q : ℝ, Geometric E q ∧ Geometric F q ∧ Geometric V q := by
  have h₁ := h.grow_den he
  have h₂ := h.grow_num hf h₁
  exact ⟨_,h₂,h₁,h.grow_all h₂ h₁⟩

end Saturated

end Directions.Critical
