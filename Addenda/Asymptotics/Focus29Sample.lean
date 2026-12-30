module

public import Addenda.Asymptotics.Focus29Compare

/-!
# The observed sample and its real crossing times

Given one observer, a selected center and a ranked list of other
endpoints, use the scale of that center only. The two other observations
in a common-anchor test need not be in the same rank block.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Steps Burst

variable {P : Finset ℂ} {E F : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {x y z : ℂ}
    {μ d : ℝ} {s : (ℂ × ℂ) → ℝ} {v : ℕ → ℝ} {B C D H A L R T k q n M K i j b : ℕ}
variable {α : Type} [Fintype α] {g : α → ℝ} {a : ℂ × ℂ}

theorem read {f : ℕ → ℂ × ℂ} (he : ∀ i, Long P B (f i))
    (ha : ∀ i, (f i).2 = x) (μ d : ℝ) (i j : ℕ) (hne : span (f i) ≠ span (f j)) :
    ∃ e ∈ slopeSet P, time (fun i => span (f i)) (fun i => ordinate μ d (f i)) i j =
      μ*(e-d) := by
  have hu : (f j).1.re ≠ (f i).1.re := by
    intro h
    apply hne
    unfold span
    rw [ha i,ha j,h]
  refine ⟨slope (f j).1 (f i).1,Wiring.Edge.mem (i := tick P (f j).1 (f i).1)
    ⟨(he j).fst,(he i).fst,ne_of_apply_ne _ hu,rfl⟩,?_⟩
  simp only [time,ordinate,span]
  rw [ha i,ha j,sub_sub_sub_cancel_left,sub_sub_sub_cancel_left,
    readout_sub hu,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hu)]

theorem view_star {L : ℕ → ℕ} {u : ℕ → ℕ → ℝ} {f : ℕ → ℂ × ℂ}
    (hb : 0 < B) (hA : 0 < A) (hC : 0 < C) (hP : Bounded P B) (hl : ∀ k, 0 < L k)
    (hr : A*(n+1) < M) (hj : H*n ≤ M) (hK : 1+(2*M+2*n+1)*(n+1) ≤ K)
    (he : ∀ e ∈ F, Located P B A C M s e)
    (hs : ∀ e ∈ F, Thin P B C L u n e) (hx : ∀ e ∈ F, e.2 = x)
    (hap : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → Apart P (4*A) e f)
    (ha : a ∈ F) (hg : Covers (slopeSet P) g K M (s a) (angle a))
    (hi : Set.InjOn f ↑(range n))
    (hf : ∀ i, f i ∈ F ∧ |shift P (angle a) (f i)| ≤ H*(i+1:ℝ)) :
    ∃ x' y' z', View (growth B C H) (area B A C) L (fun k => width B (height B C*L k))
      n g x' y' z' := by
  let p (i : ℕ) := if i < n then f i else a
  have hp (i) : p i ∈ F ∧ |shift P (angle a) (p i)| ≤ H*(i+1:ℝ) ∧
      |shift P (angle a) (p i)| ≤ M := by
    unfold p
    split_ifs with h
    · refine ⟨(hf i).1,(hf i).2,(hf i).2.trans ?_⟩
      exact_mod_cast (Nat.mul_le_mul_left H (Nat.succ_le_of_lt h)).trans hj
    have ht : shift P (angle a) a = 0 := sub_self _
    rw [ht,abs_zero]
    exact ⟨ha,by positivity,by positivity⟩
  have hi' : Set.InjOn p ↑(range n) := by
    intro i h₁ j h₂ ht
    unfold p at ht
    rw [ite_eq_left (mem_range.mp h₁),ite_eq_left (mem_range.mp h₂)] at ht
    exact hi h₁ h₂ ht
  have h₁ (i) := (he _ (hp i).1).1
  have h₂ (i) := hx _ (hp i).1
  have h₃ (i) := hs _ (hp i).1
  have h₄ (i) := growth_bound hP (he a ha) (h₁ i) (hp i).2.2 (hp i).2.1
  have hn' : n ≤ M+1 := by
    have := Nat.le_mul_of_pos_left (n+1) hA
    omega
  have hd := (he a ha).2.2.1 n hn'
  have hread := read h₁ h₂ (s a) (angle a)
  refine ⟨fun i => span (p i),fun i => ordinate (s a) (angle a) (p i),
    fun i => shift P (angle a) (p i),⟨fun i => ⟨(h₄ i).1,(h₄ i).2.1⟩,
    fun i => (h₄ i).2.2,?_,narrow hb hC hP hl h₁ h₂ h₃ hi' (angle a),?_,?_⟩⟩
  · intro i hit j hjt hne
    exact det_bound hb hA hC (he a ha) (he _ (hp i).1) (h₁ j)
      (hap a ha _ (hp i).1) (hp i).2.2 (hap _ (hp i).1 _ (hp j).1
        (fun h => hne (hi' (mem_range.mpr hit) (mem_range.mpr hjt) h)))
  · intro i _ j _ hij hu
    obtain ⟨e,he₀,h₁⟩ := hread i j hij
    rw [h₁] at hu ⊢
    exact hg.near (he a ha).1.direction hd hr hK he₀ hu
  intro i _ k _ j _ hij hkj hu hv
  obtain ⟨e,he₀,h₁⟩ := hread i j hij
  obtain ⟨b,hb₀,h₂⟩ := hread k j hkj
  rw [h₁] at hu ⊢
  rw [h₂] at hv ⊢
  exact hg.near_pair hd hr hK he₀ hb₀ hu hv

end Directions.BandGap.Escape28.Clock.Focus
