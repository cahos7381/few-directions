module

public import Directions.NearMinimum.LevelRowsLabels

/-!
# A full class gives every parameter as a starting point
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

def choices (g : ℕ) := (g-1)*(g-2)

theorem choices_count (ho : (1:G)∈H') :
    (H'.erase 1).offDiag.card=choices H'.card := by
  rw [offDiag_card,card_erase_of_mem ho,choices,show H'.card-2=H'.card-1-1 by omega, Nat.mul_sub (H'.card-1) (H'.card-1), mul_one]

theorem stabilizer_group (hx : X'.Nonempty) : IsFiniteSubgroup X'.mulStabilizer :=
  ⟨one_mem_mulStabilizer hx,mul_mem_mulStabilizer hx,inv_mem_mulStabilizer hx⟩

theorem stabilizer_iff (h : X'.Nonempty) :
    a' ∈ X'.mulStabilizer ↔ ∀ x ∈ X', a'*x ∈ X' := by
  rw [mem_mulStabilizer_iff h]
  have he : a' • X'=translate a' X' := by
    ext
    rw [mem_smul_finset,mem_translate_iff]
    rfl
  rw [he]
  exact ⟨fun h _ hx => h ▸ mem_translate hx,fun ht =>
    eq_of_subset_of_card_le (image_subset_iff.mpr ht) (card_translate ..).ge⟩

theorem Flat.points_pos (c : Duo.Parameters P G) (h : Flat P I T d) :
    (points c).Nonempty := card_pos.mp (by rw [points_size];have := h.size;omega)

theorem in_options (hu : three e₀ ⊆ H') (hv : (three e₀).card=3) :
    e₀ ∈ (H'.erase 1).offDiag := by
  obtain ⟨u,v⟩ := e₀
  simp only [three] at hv
  have hb : ({u,v} : Finset G).card≤2 := card_le_two
  have hh : u≠1 ∧ v≠1 ∧ u≠v := by
    by_contra! h
    by_cases h₁ : u=1
    · rw [←h₁,insert_idem] at hv;omega
    by_cases h₂ : v=1
    · rw [←h₂,insert_comm,insert_eq_of_mem (mem_singleton_self v)] at hv;omega
    have he := h h₁ h₂
    rw [he,insert_eq_of_mem (mem_singleton_self v)] at hv
    exact (show ({1,v} : Finset G).card≤2 from card_le_two).not_gt (by omega)
  exact mem_offDiag.mpr ⟨mem_erase.mpr ⟨hh.1,hu (by simp [three])⟩,
    mem_erase.mpr ⟨hh.2.1,hu (by simp [three])⟩,hh.2.2⟩

variable (cfg : Config P I T) (c : Duo.Parameters P G)
include cfg

theorem flat_starts (hsq : SquareBound G) (h : Flat P I T d)
    (he : e₀ ∈ labels c I T) : starts c I T e₀=points c := by
  apply eq_of_subset_of_card_le (starts_sub cfg c)
  rw [points_size,starts_size cfg]
  by_contra! hh
  have ht : I.card<d*P.card := by
    rw [row_sum c I T,←flat_labels cfg c hsq h,←Nat.nsmul_eq_mul,←sum_const]
    exact sum_lt_sum (fun _ _ => flock_le cfg c _) ⟨_,he,hh⟩
  exact ht.ne h.rows

theorem flat_periods (hsq : SquareBound G) (h : Flat P I T d)
    (he : e₀ ∈ labels c I T) : three e₀ ⊆ (points c).mulStabilizer := by
  intro t ht
  apply (stabilizer_iff (h.points_pos c)).mpr
  intro x hx
  rw [←flat_starts cfg c hsq h he] at hx
  exact valid cfg c hx t ht

theorem flat_choices (hsq : SquareBound G) (h : Flat P I T d) :
    3≤(points c).mulStabilizer.card ∧ d≤choices (points c).mulStabilizer.card := by
  have ht : labels c I T ⊆ ((points c).mulStabilizer.erase 1).offDiag := by
    exact fun _ he => in_options (flat_periods cfg c hsq h he) (effective cfg c he)
  have hh := card_le_card ht
  rw [choices_count (one_mem_mulStabilizer (h.points_pos c)),flat_labels cfg c hsq h] at hh
  refine ⟨?_,hh⟩
  by_contra! h₀
  simp only [choices,Nat.sub_eq_zero_of_le (show (points c).mulStabilizer.card≤2 by omega),
    mul_zero] at hh
  exact (h.pos.not_ge hh)


end Board

end CompleteViews

end Directions
