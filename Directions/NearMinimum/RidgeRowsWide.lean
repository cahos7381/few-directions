module

public import Directions.NearMinimum.RidgeRowsSurplus

/-!
# Many exact periods force one orbit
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
variable (cfg : Config P I T) (c : Duo.Parameters P G)
include cfg

theorem largest (hs : Ample P I D) (hc : (colors P I T).card ≤ D*P.card) :
    ∃ e ∈ labels c I T, I.card ≤ D*(starts c I T e).card := by
  have hv : 0<I.card := by have := hs.2;omega
  have hn : (labels c I T).Nonempty :=
    (card_pos.mp hv).image (fun i => profile c (T i))
  obtain ⟨e,he,ha⟩ := exists_max_image _ (fun i => (flock c I T i).card) hn
  refine ⟨e,he,?_⟩
  rw [starts_size cfg,row_sum c I T,←label_eq cfg c hs hc]
  exact sum_le_card_nsmul _ _ _ ha

theorem symmetry_size (hsq : SquareBound G) (hs : Ample P I D)
    (hc : (colors P I T).card ≤ D*P.card) :
    ∃ a ∈ points c, 19 ≤ (periods (points c) a).card ∧
      I.card ≤ D*(periods (points c) a).card := by
  obtain ⟨e,he,hl⟩ := largest cfg c hs hc
  have hv := high cfg c hs hc he
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(starts c I T e).card by omega)
  have hu := card_le_card
    (period_includes ha (starts_sub cfg c) (constant cfg c hsq hs hc he))
  rw [card_translate] at hu
  exact ⟨a,starts_sub cfg c ha,hv.trans hu,hl.trans (Nat.mul_le_mul_left _ hu)⟩

theorem one_orbit (hsq : SquareBound G) (hs : Ample P I D)
    (hc : (colors P I T).card ≤ D*P.card) (hd : D*P.card < 2*I.card) :
    ∃ a ∈ points c, ∃ H : Finset G, IsFiniteSubgroup H ∧ H.card=P.card ∧
      translate a H=points c := by
  obtain ⟨a,ha,_,hu⟩ := symmetry_size cfg c hsq hs hc
  have ht : (points c).card < 2*(periods (points c) a).card := by
    rw [points_size]
    apply lt_of_mul_lt_mul_left' (a:=D)
    linarith only [hd,hu]
  have h₁ := period_full ha ht
  have h₂ := congrArg Finset.card h₁
  rw [card_translate,points_size] at h₂
  exact ⟨a,ha,_,period_group ha,h₂,h₁⟩

include c in
theorem saturation (hsq : SquareBound G) (hs : Ample P I D)
    (hc : (colors P I T).card ≤ D*P.card) : (colors P I T).card = D*P.card := by
  rw [color_sum cfg c,←label_eq cfg c hs hc,←Nat.nsmul_eq_mul,←sum_const]
  exact sum_congr rfl (fun _ he => by rw [←products_size cfg,full_bucket cfg c hsq hs hc he])


end Board

end CompleteViews

end Directions
