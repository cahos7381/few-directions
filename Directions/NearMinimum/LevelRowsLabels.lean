module

public import Directions.NearMinimum.SharpRowsModel

/-!
# Counting labels at the left endpoint of a constant interval
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

variable {U' V' H' M' Q' R' : Finset G} {u' v' m' q' : G}

structure Flat (P : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri) (d : ℕ) : Prop where
  size : 3*(d+2)+40<P.card
  pos : 0<d
  rows : I.card=d*P.card
  cost : (colors P I T).card+4 ≤ (d+1)*P.card

variable (cfg : Config P I T) (c : Duo.Parameters P G)
include cfg

theorem cost_of_many (hsq : SquareBound G)
    (hl : 18≤(flock c I T e₀).card) :
    P.card ≤ (bucket c I T e₀).card := by
  have ht : 6*3 ≤ (starts c I T e₀).card := by rwa [starts_size cfg]
  have h₁ := ((supports cfg c e₀).cover hsq).size ht (by omega)
  rwa [points_size,products_size cfg] at h₁

theorem flat_labels (hsq : SquareBound G) (h : Flat P I T d) :
    (labels c I T).card=d := by
  have hn := h.size
  have hr := h.rows
  have hc := h.cost
  have hu := labels_bound cfg c (by omega : 3*((d+1)+1)<P.card) (by omega)
  have hp : d ≤ (labels c I T).card :=
    Nat.le_of_mul_le_mul_right (hr ▸ total_rows cfg c : d*P.card≤_) (by omega)
  by_contra! hd
  have hs : (labels c I T).card=d+1 := by omega
  have hh : ∃ e ∈ labels c I T, (bucket c I T e).card<P.card := by
    by_contra! h
    have ht : (d+1)*P.card ≤ (colors P I T).card := by
      rw [←hs,←Nat.nsmul_eq_mul,←sum_const,color_sum cfg c]
      exact sum_le_sum h
    omega
  obtain ⟨e,he,hl⟩ := hh
  let S := (labels c I T).erase e
  have hh' : S.card=d := by rw [card_erase_of_mem he,hs,Nat.add_sub_cancel]
  have small : (flock c I T e).card < 18 :=
    lt_of_not_ge fun h => hl.not_ge (cost_of_many cfg c hsq h)
  have many {f} (hf : f ∈ S) : 18 ≤ (flock c I T f).card := by
    have hw : I.card ≤ (flock c I T e).card+(flock c I T f).card+(S.erase f).card*P.card := by
      rw [row_sum c I T,←add_sum_erase _ _ he,←add_sum_erase _ _ hf,←add_assoc]
      exact Nat.add_le_add_left (sum_le_card_nsmul _ _ _ (fun _ _ => flock_le cfg c _)) _
    have ht : (S.erase f).card*P.card+P.card=d*P.card := by
      rw [←add_one_mul,card_erase_add_one hf,hh']
    omega
  have ht : S.card*P.card ≤ ∑ f ∈ S, (bucket c I T f).card := by
    rw [←Nat.nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun _ hf => cost_of_many cfg c hsq (many hf)
  have hb := bucket_le cfg c he
  rw [hh'] at ht
  rw [color_sum cfg c,←add_sum_erase _ _ he,add_one_mul] at hc
  unfold S at ht
  omega


end Board

end CompleteViews

end Directions
