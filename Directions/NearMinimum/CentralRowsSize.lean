module

public import Directions.NearMinimum.CentralRowsClasses

/-!
# Bounding the total number of classes and rows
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
variable (cfg : Config P I T) (c : Duo.Parameters P G)
include cfg

theorem bucket_mem (hi : i ∈ flock c I T e₀) (hp : p ∈ P) (hn : p ∉ (T i).pts) :
    ink (T i) p ∈ bucket c I T e₀ := by
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨in_colors hi hp hn,(reading c (cfg.proper _ hi) hp hn).trans he⟩

theorem bucket_le (he : e₀ ∈ labels c I T) : P.card ≤ (bucket c I T e₀).card+3 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have ha := cfg.proper i hi
  have ht : (P \ (T i).pts).card ≤ (bucket c I T (profile c (T i))).card := by
    apply card_le_card_of_injOn (ink (T i))
    · intro p hp
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
      exact bucket_mem cfg c (mem_filter.mpr ⟨hi,rfl⟩) hp hn
    intro p hp q hq h
    obtain ⟨hp,h₁⟩ := mem_sdiff.mp hp
    obtain ⟨hq,h₂⟩ := mem_sdiff.mp hq
    exact rays_inj cfg.gen ha hp hq h₁ h₂ ((ink_eq h₁ h₂).mpr h)
  have hh := card_sdiff_add_card_eq_card (Tri.mem ha)
  rw [Tri.card ha] at hh
  omega

theorem labels_bound (hn : 3*(D+1)<P.card) (hc : (colors P I T).card ≤ D*P.card) :
    (labels c I T).card ≤ D := by
  have h₀ : (labels c I T).card*(P.card-3) ≤ D*P.card := by
    rw [←Nat.nsmul_eq_mul,←sum_const]
    apply le_trans _ hc
    rw [color_sum cfg c]
    exact sum_le_sum (fun e he => Nat.sub_le_iff_le_add.mpr (bucket_le cfg c he))
  by_contra! h
  have hh := (Nat.mul_le_mul_right _ h).trans h₀
  have he : P.card-3+3=P.card := by omega
  linarith only [hh,hn,congrArg ((D+1)*·) he]

theorem total_rows :
    I.card ≤ (labels c I T).card*P.card := by
  rw [row_sum c I T,← Nat.nsmul_eq_mul,←sum_const]
  exact sum_le_sum (fun e _ => flock_le cfg c e)

include c in
theorem upper (hn : 3*(D+1)<P.card) (hc : (colors P I T).card ≤ D*P.card) :
    I.card ≤ D*P.card :=
  (total_rows cfg c).trans (Nat.mul_le_mul_right _ (labels_bound cfg c hn hc))


end Board

end CompleteViews

end Directions
