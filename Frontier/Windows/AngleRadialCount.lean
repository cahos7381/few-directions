/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleRadial

/-!
# Charging sparse distance layers to nearby centres
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {A₀ : ℝ} {E : Finset (ℂ × ℂ)}

def Support (P : Finset ℂ) (A : ℝ) (L : ℕ) (e : ℂ × ℂ) :=
  ∃ z ∈ layer P A e.1 e.2, Close L (tick P e.2 z) (tick P e.2 e.1)

def Broad (P : Finset ℂ) (A : ℝ) (k : ℕ) (x y : ℂ) :=
  P.card ≤ (layer P (32*A) x y).card*k

def tagged (P : Finset ℂ) (K L : ℕ) (y z : ℂ) :=
  P.filter fun x => Short P K (y,x) ∧ Close L (tick P y z) (tick P y x)

theorem tagged_size (hc : Rank.Projection.Clean P) (y z : ℂ) :
    (tagged P K L y z).card ≤ K*(2*L+1) := by
  let i := tick P y z
  let I := Icc (i-L) (i+L)
  have hs : I.card ≤ 2*L+1 := by
    rw [show I = Icc (i-L) (i+L) from rfl,Nat.card_Icc];omega
  let U := (tagged P K L y z).image fun x => (y,x)
  have hu (e : ℂ × ℂ) (he : e ∈ U) : Short P K e ∧
      blockKey P 1 e ∈ ({y} : Finset ℂ) ×ˢ I := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
    refine ⟨h₁,mem_product.mpr ⟨mem_singleton_self _,?_⟩⟩
    change tick P y x / 1 ∈ I
    change Close L i (tick P y x) at h₂
    unfold Close at h₂
    rw [Nat.div_one]
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have h := charge_block hc (show 0 < 1 by decide) (K:=K) (E:=U)
    (fun e he => (hu e he).1) (fun e he => (hu e he).2)
  unfold U at h
  rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    card_product,card_singleton,one_mul,mul_one] at h
  exact h.trans (Nat.mul_le_mul_left _ hs)

def loans (E : Finset (ℂ × ℂ)) (P : Finset ℂ) (A : ℝ) (u y : ℂ) :=
  E.filter fun e => e.2 = y ∧ u ∈ tiny P (32*A) e.1 e.2

theorem loans_size (hc : Rank.Projection.Clean P) (hA : 1 ≤ A₀)
    (he : ∀ e ∈ E, Short P K e) (hh : ∀ e ∈ E, Support P A₀ L e)
    (hs : ∀ e ∈ E, ¬Broad P A₀ k e.1 e.2) (u y : ℂ) :
    (loans E P A₀ u y).card*k ≤ K*(2*L+1)*P.card := by
  let U := loans E P A₀ u y
  let S := layer P (4*A₀) u y
  rcases U.eq_empty_or_nonempty with hu|⟨e,he'⟩
  · change U.card*k ≤ _
    rw [hu,card_empty,zero_mul];exact Nat.zero_le _
  have h₁ : S.card*k ≤ P.card := by
    obtain ⟨he',ht,hu⟩ := mem_filter.mp he'
    unfold S
    rw [←ht]
    exact (Nat.mul_le_mul_right _ (card_le_card (recover_center hA hu))).trans
      (le_of_not_ge (hs e he'))
  have h₂ : U.card ≤ (S.biUnion (tagged P K L y)).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro e he'
      obtain ⟨he',ht,hu⟩ := mem_filter.mp he'
      obtain ⟨z,hz,h₃⟩ := hh _ he'
      have h₄ := he _ he'
      unfold S
      rw [←ht]
      exact mem_biUnion.mpr ⟨z,layer_contains hA hu hz,mem_filter.mpr
        ⟨(mem_offDiag.mp h₄.1).1,h₄.swap,h₃⟩⟩
    intro e he' f hf heq
    exact Prod.ext heq ((mem_filter.mp he').2.1.trans (mem_filter.mp hf).2.1.symm)
  calc
    _ ≤ (∑ z ∈ S, (tagged P K L y z).card)*k :=
      Nat.mul_le_mul_right _ (h₂.trans card_biUnion_le)
    _ ≤ (∑ _ ∈ S, K*(2*L+1))*k :=
      Nat.mul_le_mul_right _ (sum_le_sum fun z _ => tagged_size hc _ z)
    _ = K*(2*L+1)*(S.card*k) := by rw [sum_const,smul_eq_mul];ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁

theorem loans_total (hc : Rank.Projection.Clean P) (hA : 1 ≤ A₀)
    (he : ∀ e ∈ E, Short P K e) (hh : ∀ e ∈ E, Support P A₀ L e)
    (hs : ∀ e ∈ E, ¬Broad P A₀ k e.1 e.2) :
    (∑ e ∈ E, (tiny P (32*A₀) e.1 e.2).card)*k ≤ K*(2*L+1)*P.card^3 := by
  have h (u : ℂ) : ∑ y ∈ P, (loans E P A₀ u y).card =
      (E.filter fun e => u ∈ tiny P (32*A₀) e.1 e.2).card := by
    have h₁ (y : ℂ) : loans E P A₀ u y =
        (E.filter fun e => u ∈ tiny P (32*A₀) e.1 e.2).filter fun e => e.2 = y := by
      ext;simp [loans,and_comm,and_left_comm]
    simp only [h₁]
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    apply filter_true_of_mem
    intro e he'
    exact (mem_offDiag.mp (he _ (mem_filter.mp he').1).1).2.1
  have h₁ : ∑ e ∈ E, (tiny P (32*A₀) e.1 e.2).card =
      ∑ u ∈ P, ∑ y ∈ P, (loans E P A₀ u y).card := by
    simp only [h,card_filter,tiny,mem_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro u hu
    simp [hu]
  rw [h₁,sum_mul]
  apply le_trans (b:=∑ _ ∈ P, ∑ _ ∈ P, K*(2*L+1)*P.card)
  · apply sum_le_sum
    intro u _
    rw [sum_mul]
    exact sum_le_sum fun y _ => loans_size hc hA he hh hs u y
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  exact le_of_eq (by ring)

end Directions.BandGap.Lift.Angles
