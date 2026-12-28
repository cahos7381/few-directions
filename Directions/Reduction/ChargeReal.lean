module

public import Directions.Reduction.ChargeWeighted
public import Directions.Reduction.JamisonMedian

/-!
# The optimal weighted inequality for arbitrary nonnegative real masses
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Charge

open scoped Classical
open Occupancy
variable {V : Finset ℂ} {w M : ℂ → ℝ}

def bounds (V : Finset ℂ) (w M : ℂ → ℝ) :=
  ∀ d∈codes V, ∀ S ⊆ V, 2 ≤ S.card →
    (∀ x∈S, ∀ y∈S, det (Occupancy.axis d) x = det (Occupancy.axis d) y) → ∑ q∈S, w q ≤ M d

theorem bounds.nonneg (hm : bounds V w M) (hw : ∀ x∈V, 0 ≤ w x) (d : ℂ) (hd : d∈codes V) :
    0 ≤ M d := by
  obtain ⟨x,hx,y,hy,hne,he⟩ := mem_codes.mp hd
  have hs : ({x,y} : Finset ℂ) ⊆ V := insert_subset hx (singleton_subset_iff.mpr hy)
  have he' : det (Occupancy.axis d) x = det (Occupancy.axis d) y := by
    rw [←he]
    exact same_level hx hy hne
  refine (sum_nonneg (fun a ha => hw a (hs ha))).trans (hm d hd _ hs (card_pair hne).ge ?_)
  intro a ha b hb
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | rfl | exact he' | exact he'.symm

theorem bounds.round (hm : bounds V w M) (hw : ∀ x∈V, 0 ≤ w x) (k : ℕ) :
    capacity V (fun x => ⌊(k:ℝ)*w x⌋₊) (fun d => ⌊(k:ℝ)*M d⌋₊) := by
  intro d hd S hs hn he
  apply Nat.le_floor
  rw [Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm d hd S hs hn he) (Nat.cast_nonneg k))
  rw [mul_sum]
  exact sum_le_sum (fun x hx => Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) (hw x (hs hx))))

theorem bounds.scaled (hm : bounds V w M) (hw : ∀ x∈V, 0 ≤ w x)
    (hn : ¬Collinear ℝ (V : Set ℂ)) (k : ℕ) :
    (k:ℝ)*(2*(∑ x∈V, w x) - ∑ d∈codes V, M d) ≤ 2*V.card := by
  have ht := weighted Median.opposed hn (hm.round hw k)
  have hr := Nat.cast_le (α:=ℝ) |>.mpr ht
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_sum] at hr
  have hu := sum_le_sum (s:=V) (fun x _ => (Nat.lt_floor_add_one ((k:ℝ)*w x)).le)
  have hv := sum_le_sum (s:=codes V) (fun d hd =>
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (hm.nonneg hw d hd)))
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hu
  rw [←mul_sum] at hv
  linarith only [hu,hv,hr]

theorem real_weight (hm : bounds V w M) (hw : ∀ x∈V, 0 ≤ w x) (hn : ¬Collinear ℝ (V : Set ℂ)) :
    2*(∑ x∈V, w x) ≤ ∑ d∈codes V, M d := by
  by_contra! he
  obtain ⟨k,hk⟩ := exists_nat_gt ((2*V.card:ℝ)/(2*(∑ x∈V, w x) - ∑ d∈codes V, M d))
  exact ((div_lt_iff₀ (sub_pos.mpr he)).mp hk).not_ge (hm.scaled hw hn k)

end Charge

end Directions
