/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Boundary.MNInput

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! Finite neighbourhood counts with a scalar scale. Only membership
and cardinality are used. The underlying sets may be infinite. -/

open Real
open scoped Pointwise
variable {K : IntermediateField ℚ ℂ} {ρ σ : ℝ} {D c m : ℕ} {A B T : Finset ℂ}
  {u x y t a : ℂ} {S W : Set ℂ}

def zone (A : Finset ℂ) (S : Set ℂ) (t x : ℂ) :=
  A.filter fun y => (y-x)/t∈S

def num (A : Finset ℂ) (S : Set ℂ) (t x : ℂ) : ℝ := (zone A S t x).card

def gain (A : Finset ℂ) (S : Set ℂ) (u : ℂ) (m : ℕ) (t x : ℂ) :=
  log (num A S (u^m*t) x)-log (num A S t x)

theorem mem_zone : y∈zone A S t x ↔ y∈A ∧ (y-x)/t∈S := mem_filter

theorem num_nonneg (A : Finset ℂ) (S : Set ℂ) (t x : ℂ) : 0≤num A S t x := by
  unfold num
  positivity

theorem num_one (h : 0∈S) (t : ℂ) (hx : x∈A) : 1≤num A S t x := by
  have hx' : x∈zone A S t x := mem_zone.mpr ⟨hx,by simpa using h⟩
  unfold num
  exact_mod_cast card_pos.mpr ⟨_,hx'⟩

theorem num_pos (h : 0∈S) (t : ℂ) (hx : x∈A) : 0<num A S t x :=
  zero_lt_one.trans_le (num_one h t hx)

theorem num_mono (h : A⊆B) (S : Set ℂ) (t x : ℂ) :
    num A S t x ≤ num B S t x := Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))

theorem num_wide (h : S⊆W) (A : Finset ℂ) (t x : ℂ) :
    num A S t x ≤ num A W t x := Nat.cast_le.mpr (card_le_card (fun _ hy =>
      mem_zone.mpr ⟨(mem_zone.mp hy).1,h (mem_zone.mp hy).2⟩))

theorem num_sub (h : A⊆B) (S : Set ℂ) (t x : ℂ) :
    num (B \ A) S t x + num A S t x = num B S t x := by
  have he : zone (B \ A) S t x=zone B S t x \ zone A S t x := by
    ext y
    rw [mem_zone,Finset.mem_sdiff,Finset.mem_sdiff,mem_zone,mem_zone]
    tauto
  unfold num
  have hs : zone A S t x⊆zone B S t x := filter_subset_filter _ h
  rw [he,←Nat.cast_add,card_sdiff_add_card_eq_card hs]

theorem num_nested (h : ∀ z∈S, u⁻¹*z∈S) (A : Finset ℂ) (t x : ℂ) :
    num A S t x ≤ num A S (u*t) x := by
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro y hy
  obtain ⟨hy,hh⟩ := mem_zone.mp hy
  refine mem_zone.mpr ⟨hy,?_⟩
  rw [show (y-x)/(u*t)=u⁻¹*((y-x)/t) by simp only [div_eq_mul_inv,mul_inv];ring]
  exact h _ hh

theorem num_power (h : ∀ z∈S, u⁻¹*z∈S) (A : Finset ℂ) (t x : ℂ) (m : ℕ) :
    num A S t x ≤ num A S (u^m*t) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',mul_assoc]
    exact ih.trans (num_nested h _ _ _)

theorem gain_nonneg (h : Cover K u ρ D c m T) (t : ℂ) (hx : x∈A) :
    0 ≤ gain A h.S u m t x :=
  sub_nonneg.mpr (log_le_log (num_pos h.zero t hx) (num_power h.nested _ _ _ m))

end Directions.Critical.ComplexGap.Mixed.Neigh
