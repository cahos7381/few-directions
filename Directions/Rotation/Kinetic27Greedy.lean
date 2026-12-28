module

public import Directions.Rotation.Kinetic27Approx

/-!
# Finite adaptive motion with a minimum attempted step size
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {M : Motion} {A B x y s t a b δ κ : ℝ}

theorem jump_path (h : Jump M a b δ s x t y) (ha : 0 < a) (hb : 0 < b)
    (hst : s ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (κ B : ℝ) :
    Approx M a b δ κ B s t (bridge M a s x y) (fun _ => 0) := by
  obtain ⟨hy,hδ,h₁,h₂⟩ := h
  rw [abs_of_nonneg (sub_nonneg.mpr (M.mono hst))] at hδ h₁ h₂
  have hr := bridge_path M s ha.le hx hy
  refine ⟨hr,timed_const _ zero_le_one _,monotone_const,?_,?_,?_⟩
  · rw [bridge_from,bridge_to hst h₁.le,sub_self,mul_zero,add_zero]
    exact h₂.le
  · intro u hu
    have h₀ : M.clock u-M.clock s ≤ δ :=
      (sub_le_sub (M.mono hu.2) le_rfl).trans hδ.le
    have h₃ := (hr.gap hu.1).trans (mul_le_mul_of_nonneg_left h₀ (by positivity))
    rw [sub_self,mul_zero,add_zero]
    exact h₃.trans (le_add_of_nonneg_left (mul_nonneg hb.le (sub_nonneg.mpr (M.mono hu.1))))
  exact fun _ _ _ _ _ h => (lt_irrefl _ h).elim

theorem forced_path (h : ¬Available M a b δ κ B s x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hst : s ≤ t) (ht : t ≤ s+κ) (hx : x ∈ Icc (0:ℝ) 1) :
    Approx M a b δ κ B s t (fun _ => x) M.clock := by
  have he {u : ℝ} (hsu : s ≤ u) :
      M.gap s x u x ≤ b*(M.clock u-M.clock s) + 2*(M.clock u-M.clock s) := by
    have hp := sub_nonneg.mpr (M.mono hsu)
    have hu := M.upper s x u x hx hx
    rw [sub_self,abs_zero,zero_add,abs_of_nonneg hp] at hu
    exact hu.trans (le_add_of_nonneg_left (mul_nonneg hb.le hp))
  refine ⟨⟨fun _ => hx,timed_const _ ha.le _⟩,?_,M.mono,he hst,?_,?_⟩
  · intro u v h
    rw [one_mul,abs_of_nonneg (sub_nonneg.mpr (M.mono h))]
  · exact fun _ hu => (he hu.1).trans (le_add_of_nonneg_right (by positivity))
  exact fun u v hu huv hv _ => ⟨s,le_rfl,by linarith only [ht,huv,hv],hu.trans huv,h⟩

theorem greedy_finite (M : Motion) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) (hk : 0 < κ)
    (n : ℕ) (hAB : A ≤ B) (hn : B ≤ A+n*κ) (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ f g : ℝ → ℝ, f A = x ∧ Approx M a b δ κ B A B f g := by
  induction n generalizing A x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hn
    have hb' := hAB.antisymm hn
    subst B
    have h : ¬Available M a b δ κ A A x := by
      rintro ⟨t,_,h₁,h₂,_⟩
      linarith only [h₁,h₂,hk]
    exact ⟨_,_,rfl,forced_path h ha hb hd le_rfl (by linarith) hx⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    by_cases hv : Available M a b δ κ B A x
    · obtain ⟨t,y,h₁,h₂,h⟩ := hv
      have hat : A ≤ t := by linarith only [h₁,hk]
      obtain ⟨f,g,hf,hg⟩ := ih h₂ (by linarith only [hn,h₁]) h.1
      have he : bridge M a A x y t = f t := by
        rw [hf]
        apply bridge_to hat
        have h₃ := h.2.2.1.le
        rwa [abs_of_nonneg (sub_nonneg.mpr (M.mono hat))] at h₃
      have hh := (jump_path h ha hb hat hx κ B).concat hg.normalized hat h₂ he
        (show 0 = g t-g t from (sub_self _).symm)
      exact ⟨_,_,(paste_left _ _ hat).trans (bridge_from _ _ _ _ _),hh⟩
    rcases le_total B (A+κ) with ht|ht
    · exact ⟨_,_,rfl,forced_path hv ha hb hd hAB ht hx⟩
    obtain ⟨f,g,hf,hg⟩ := ih ht (by linarith only [hn]) hx
    have hat : A ≤ A+κ := le_add_of_nonneg_right hk.le
    have h₀ := forced_path hv ha hb hd hat le_rfl hx
    let c := M.clock (A+κ)-g (A+κ)
    have hg' : Approx M a b δ κ B (A+κ) B f (fun z => g z+c) := by
      refine ⟨hg.rank,?_,fun u v h => add_le_add (hg.mono h) le_rfl,?_,?_,?_⟩
      · intro u v h; simpa only [add_sub_add_right_eq_sub] using hg.speed u v h
      · simpa only [add_sub_add_right_eq_sub] using hg.cost
      · intro u h; simpa only [add_sub_add_right_eq_sub] using hg.partialCost u h
      intro u v hu huv hv he
      exact hg.witness u v hu huv hv ((add_lt_add_iff_right _).mp he)
    have hh := h₀.concat hg' hat ht hf.symm (by dsimp [c]; ring)
    exact ⟨_,_,paste_left _ _ hat,hh⟩

theorem greedy (M : Motion) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ) (hk : 0 < κ)
    (hAB : A ≤ B) (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ f g : ℝ → ℝ, f A = x ∧ g A = 0 ∧ Approx M a b δ κ B A B f g := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((B-A)/κ)
  rw [div_lt_iff₀ hk] at hn
  obtain ⟨f,g,hf,hg⟩ := greedy_finite M ha hb hd hk n hAB (by linarith) hx
  exact ⟨f,(fun t => g t-g A),hf,sub_self _,hg.normalized⟩

end Directions.Kinetic
