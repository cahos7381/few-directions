module

public import Addenda.Asymptotics.Steps28Tests
public import Mathlib.Data.Set.Finite.Basic

/-!
# Summing over the cost of repeated velocities

If at most C h^a velocities are possible with coefficient budget h^(a+2),
and two copies with the same velocity also certify it at the cost of their
vertical separation, all but O(R/Q) observations at height R have velocity
in a fixed finite set depending on Q.
-/

@[expose] public section
noncomputable section

open Finset Module

namespace Directions.BandGap.Escape28.Clock.Steps

variable {A : ℕ → ℝ → Prop} {a C Q R : ℕ} {x : ℕ → ℝ} {z : ℕ → ℤ}
    {T : Finset ℕ}

def Counts (A : ℕ → ℝ → Prop) (a C : ℕ) : Prop :=
  ∀ n, 0 < n → ∀ X : Finset ℝ, (∀ x ∈ X, A n x) → X.card ≤ C*n^a

theorem Counts.finite_at (hc : Counts A a C) (n : ℕ) (hn : 0 < n) :
    ∃ U : Finset ℝ, ∀ x, A n x → x ∈ U := by
  classical
  have hf : {x | A n x}.Finite := by
    by_contra h
    obtain ⟨T,ht,he⟩ := Set.Infinite.exists_subset_card_eq h (C*n^a+1)
    have := hc n hn T (fun _ hx => ht hx)
    omega
  exact ⟨hf.toFinset,fun x hx => hf.mem_toFinset.mpr hx⟩

theorem level_count (hc : Counts A a C) (h : ℕ) (hh : 0 < h)
    (hb : ∀ i ∈ T, (z i).natAbs ≤ R)
    (ha : ∀ i ∈ T, A (h+1) (x i)) (hr : ∀ _i ∈ T, h^(a+2) ≤ R)
    (hg : ∀ i ∈ T, ∀ j ∈ T, x i = x j → i ≠ j → h^(a+2) ≤ (z i-z j).natAbs) :
    h*(h-1)*T.card ≤ (C * 2^a * 3)*R := by
  classical
  have hc' : (T.image x).card ≤ C * (h+1)^a := by
    apply hc (h+1) (by omega)
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact ha i hi
  have hf (v) (_ : v ∈ T.image x) :
      h^(a+2) * (T.filter fun i => x i = v).card ≤ 3*1*R := by
    apply packing _ z (fun i hi => hb _ (mem_filter.mp hi).1)
    · intro i hi
      simpa using hr _ (mem_filter.mp hi).1
    intro i hi j hj hij
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    simpa using hg _ hi _ hj (he.trans hf.symm) hij
  have hsum : h^(a+2) * T.card ≤ (T.image x).card * (3*1*R) := by
    conv_lhs => rw [card_eq_sum_card_image x T,mul_sum]
    exact (sum_le_sum hf).trans (by simp)
  have he : (T.image x).card ≤ C * (2*h)^a :=
    hc'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) a))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < h^a by positivity)
  calc
    _ ≤ h^(a+2) * T.card := by
      rw [pow_add,pow_two,← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le ..)))
    _ ≤ _ := hsum
    _ ≤ C * (2*h)^a * (3*1*R) := Nat.mul_le_mul_right _ he
    _ = _ := by rw [mul_pow]; ring

theorem Counts.scarce (hc : Counts A a C) (hmono : ∀ {r t v}, r ≤ t → A r v → A t v)
    (Q : ℕ) : ∃ U : Finset ℝ, ∀ (T : Finset ℕ) (x : ℕ → ℝ) (z : ℕ → ℤ) (R : ℕ),
    (∀ i ∈ T, x i ∉ U) → (∀ i ∈ T, (z i).natAbs ≤ R) →
    (∀ i ∈ T, ∀ t : ℕ, R ≤ t^(a+2) → A t (x i)) →
    (∀ i ∈ T, ∀ j ∈ T, x i = x j → i ≠ j → ∀ t : ℕ,
       (z i-z j).natAbs < t^(a+2) → A t (x i)) →
    Q*T.card ≤ (C * 2^a * 3)*R := by
  classical
  obtain ⟨U,hU⟩ := hc.finite_at (Q+1) (Nat.succ_pos _)
  refine ⟨U,fun T x z R hu hb ha hg => ?_⟩
  have hex (i) (hi : i ∈ T) : ∃ t : ℕ, A (t+1) (x i) :=
    ⟨R,ha i hi _ ((Nat.le_succ R).trans (Nat.le_self_pow (by omega) _))⟩
  let f (i : ℕ) := if hi : i ∈ T then Nat.find (hex i hi) else 0
  have he (i) (hi : i ∈ T) : A (f i+1) (x i) := by
    rw [show f i = _ from dite_eq_left hi]
    exact Nat.find_spec (hex i hi)
  have hh (i) (hi : i ∈ T) : Q < f i := by
    by_contra! h
    exact hu i hi (hU _ (hmono (Nat.succ_le_succ h) (he i hi)))
  have hn (i) (hi : i ∈ T) : ¬ A (f i) (x i) := by
    intro ht
    have hf : f i = Nat.find (hex i hi) := dite_eq_left hi
    have hpos : 1 ≤ f i := Nat.succ_le_of_lt (Nat.zero_le Q |>.trans_lt (hh i hi))
    have hm := Nat.find_min' (hex i hi) (m := f i-1) (by rw [Nat.sub_add_cancel hpos]; exact ht)
    omega
  let W (h) := T.filter fun i => f i = h
  have hw (h : ℕ) : h*(h-1)*(W h).card ≤ (C * 2^a * 3)*R := by
    by_cases h₀ : h = 0
    · simp [h₀]
    apply level_count hc h (Nat.pos_of_ne_zero h₀) (fun i hi => hb i (mem_filter.mp hi).1)
    · intro i hi
      obtain ⟨hit,rfl⟩ := mem_filter.mp hi
      exact he i hit
    · intro i hi
      obtain ⟨hit,rfl⟩ := mem_filter.mp hi
      exact le_of_not_ge (fun hle => hn i hit (ha i hit _ hle))
    intro i hi j hj e hij
    obtain ⟨hit,rfl⟩ := mem_filter.mp hi
    exact le_of_not_gt (fun hlt => hn i hit (hg i hit j (mem_filter.mp hj).1 e hij _ hlt))
  let t := T.sup f
  have ht : Set.MapsTo f ↑T ↑(Ico (Q+1) (Q+1+t)) := fun i hi => mem_Ico.mpr
    ⟨hh i hi,by have hv : f i ≤ t := le_sup (f := f) hi; omega⟩
  rw [card_eq_sum_card_fiberwise ht]
  exact telescope (fun j => (W j).card) _ hw Q t

end Directions.BandGap.Escape28.Clock.Steps
