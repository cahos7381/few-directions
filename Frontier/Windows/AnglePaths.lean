/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleAny

/-!
# Finding a dense family at one common horizontal scale
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {E U : Finset (ℂ × ℂ)} {A₀ : ℝ}

def Packed (E : Finset (ℂ × ℂ)) (F r : ℝ) :=
  ∀ e ∈ E, r ≤ reach e.1 e.2 ∧ reach e.1 e.2 ≤ F*r

def Core (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (q : ℕ) :=
  E.filter fun e => P.card ≤ 2*q*(fan E e.1).card

theorem fans_sum (he : E ⊆ P.offDiag) : ∑ x ∈ P, (fan E x).card = E.card := by
  unfold fan
  rw [sum_card_fiberwise_eq_card_filter]
  exact congrArg Finset.card (filter_true_of_mem fun _ h => (mem_offDiag.mp (he h)).1)

theorem core_dense (he : E ⊆ P.offDiag) (hh : P.card^2 ≤ q*E.card) :
    P.card^2 ≤ 2*q*(Core P E q).card := by
  let A := E.filter fun e => ¬P.card ≤ 2*q*(fan E e.1).card
  have h₁ : (Core P E q).card + A.card = E.card := card_filter_add_card_filter_not ..
  have h₂ : 2*q*A.card ≤ P.card^2 := by
    rw [←fans_sum (P:=P) ((filter_subset ..).trans he : A ⊆ P.offDiag),mul_sum]
    apply le_trans (b:=∑ _ ∈ P, P.card)
    · apply sum_le_sum
      intro x _
      rcases (fan A x).eq_empty_or_nonempty with h|⟨e,he'⟩
      · rw [h,card_empty,mul_zero];exact Nat.zero_le _
      obtain ⟨he',hx⟩ := mem_filter.mp he'
      have h₃ := (mem_filter.mp he').2
      rw [hx] at h₃
      exact (Nat.mul_le_mul_left _ (card_le_card
        (filter_subset_filter _ (filter_subset ..)))).trans (le_of_not_ge h₃)
    rw [sum_const,smul_eq_mul,sq]
  rw [←h₁,mul_add] at hh
  linarith only [hh,h₂]

theorem core_column (he : E ⊆ P.offDiag) (hn : 0 < P.card) (hh : P.card^2 ≤ q*E.card) :
    ∃ y ∈ P, P.card ≤ 2*q*(P.filter fun x => (x,y) ∈ Core P E q).card := by
  let A := Core P E q
  have h₁ : A ⊆ P.offDiag := (filter_subset ..).trans he
  have h₂ : A.filter (fun e => e.2 ∈ P) = A :=
    filter_true_of_mem fun _ h => (mem_offDiag.mp (h₁ h)).2.1
  obtain ⟨y,hy,hm⟩ := exists_max_image P (fun y => (A.filter fun e => e.2 = y).card)
    (card_pos.mp hn)
  refine ⟨y,hy,?_⟩
  have h₃ : (A.filter fun e => e.2 = y).card ≤
      (P.filter fun x => (x,y) ∈ A).card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,z⟩ h
      obtain ⟨h,he⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_offDiag.mp (h₁ h)).1,by change z=y at he;subst z;exact h⟩
    exact fun _ ha _ hb h => Prod.ext h ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have h₄ := sum_le_sum hm
  rw [sum_card_fiberwise_eq_card_filter,h₂,sum_const,smul_eq_mul] at h₄
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [←sq,mul_left_comm]
  exact (core_dense he hh).trans
    (Nat.mul_le_mul_left _ (h₄.trans (Nat.mul_le_mul_left _ h₃)))

theorem gather (he : E ⊆ P.offDiag) (hn : 0 < P.card) (hh : P.card^2 ≤ q*E.card) :
    ∃ y ∈ P, ∃ U ⊆ E, P.card^2 ≤ (2*q)^2*U.card ∧ ∀ e ∈ U, (e.1,y) ∈ E := by
  obtain ⟨y,hy,hc⟩ := core_column he hn hh
  let X := P.filter fun x => (x,y) ∈ Core P E q
  let U := E.filter fun e => e.1 ∈ X
  refine ⟨y,hy,U,filter_subset ..,?_,?_⟩
  · have h₁ : ∀ x ∈ X, P.card ≤ 2*q*(fan E x).card := by
      intro x hx
      exact (mem_filter.mp (mem_filter.mp hx).2).2
    have h₂ := sum_le_sum h₁
    unfold fan at h₂
    rw [sum_const,smul_eq_mul,←mul_sum,sum_card_fiberwise_eq_card_filter] at h₂
    calc
      _ = P.card*P.card := sq _
      _ ≤ (2*q*X.card)*P.card := Nat.mul_le_mul_right _ hc
      _ = 2*q*(X.card*P.card) := mul_assoc ..
      _ ≤ 2*q*(2*q*U.card) := Nat.mul_le_mul_left _ h₂
      _ = _ := by ring
  intro e h
  exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).2).2).1

def Uniform (P : Finset ℂ) (A : ℝ) (k i j : ℕ) (e : ℂ × ℂ) :=
  Broad P A k e.1 e.2 ∧ Broad P A k e.2 e.1 ∧
    width P A k e.1 e.2 = i ∧ width P A k e.2 e.1 = j

def spread (A : ℝ) := ((32*A)^2)^3

theorem gather_packed (hc : Rank.Projection.Clean P) (hA : 1 ≤ A₀)
    (he : E ⊆ P.offDiag) (hn : 0 < P.card) (hh : P.card^2 ≤ q*E.card)
    (hu : ∀ e ∈ E, Uniform P A₀ k i j e) :
    ∃ U ⊆ E, P.card^2 ≤ (2*q)^2*U.card ∧ ∃ r : ℝ, 0 < r ∧ Packed U (spread A₀) r := by
  obtain ⟨y,hy,U,hU,hU',h⟩ := gather he hn hh
  have hu' : U.Nonempty := by
    apply card_pos.mp
    by_contra! h₁
    rw [Nat.eq_zero_of_le_zero h₁,mul_zero] at hU'
    exact (pow_pos hn 2).not_ge hU'
  obtain ⟨⟨x,p⟩,hx,hm⟩ := exists_min_image U (fun e => reach e.1 e.2) hu'
  obtain ⟨hx',hp,hxp⟩ := mem_offDiag.mp (he (hU hx))
  have hn' : 0 < reach x p := abs_pos.mpr (sub_ne_zero.mpr (hc.re_ne hx' hp hxp).symm)
  refine ⟨U,hU,hU',_,hn',?_⟩
  rintro ⟨u,z⟩ he'
  obtain ⟨hu',_,_⟩ := mem_offDiag.mp (he (hU he'))
  have h₁ := hu _ (hU he')
  have h₂ := hu _ (h _ he')
  have h₃ := hu _ (h _ hx)
  have h₄ := hu _ (hU hx)
  let F := (32*A₀)^2
  have hf : 0 ≤ F := sq_nonneg _
  refine ⟨hm _ he',?_⟩
  calc
    _ ≤ F*reach u y := width_le hu' hA h₁.1 (h₁.2.2.1.trans h₂.2.2.1.symm)
    _ = F*reach y u := by rw [reach_symm u y]
    _ ≤ F*(F*reach y x) := mul_le_mul_of_nonneg_left
      (width_le hy hA h₂.2.1 (h₂.2.2.2.trans h₃.2.2.2.symm)) hf
    _ = F*(F*reach x y) := by rw [reach_symm y x]
    _ ≤ F*(F*(F*reach x p)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (width_le hx' hA h₃.1 (h₃.2.2.1.trans h₄.2.2.1.symm)) hf) hf
    _ = _ := by change _ = F^3*reach x p;ring

end Directions.BandGap.Lift.Angles
