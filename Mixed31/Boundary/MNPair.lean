/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Boundary.MNReciprocal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! A failed pair consists of a nearby point and an offset for
which the translated point leaves the original set. -/

open Real
open scoped Pointwise
variable {K : IntermediateField ℚ ℂ} {ρ σ : ℝ} {D c m : ℕ} {A B T : Finset ℂ}
  {u x y t a : ℂ} {S W : Set ℂ}

def failed (A : Finset ℂ) (w : ℂ) := A.filter fun y => y+w∉A

def misses (A T : Finset ℂ) (S : Set ℂ) (t x : ℂ) :=
  ∑ a∈T, num (failed A (t*a)) S t x

def arrive (t : ℂ) (p : ℂ × ℂ) := p.2+t*p.1

def good (A T : Finset ℂ) (S : Set ℂ) (t x : ℂ) :=
  (T ×ˢ zone A S t x).filter fun p => arrive t p∈A

def bad (A T : Finset ℂ) (S : Set ℂ) (t x : ℂ) :=
  (T ×ˢ zone A S t x).filter fun p => arrive t p∉A

theorem failed_small {w : ℂ} {e : ℕ} (hw : Step A e w) : (failed A w).card≤e := by
  refine le_trans ?_ hw.2
  apply card_le_card_of_injOn (fun y : ℂ => y+w) _ hw.1.injOn
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact mem_sdiff.mpr ⟨mem_image_of_mem _ hy,he⟩

theorem misses_nonneg (A T : Finset ℂ) (S : Set ℂ) (t x : ℂ) :
    0 ≤ misses A T S t x := sum_nonneg fun _ _ => num_nonneg ..

theorem bad_fibre (ha : a∈T) (A : Finset ℂ) (S : Set ℂ) (t x : ℂ) :
    (bad A T S t x).filter (fun p => p.1=a) =
      (zone (failed A (t*a)) S t x).image (fun y => (a,y)) := by
  ext ⟨u,y⟩
  constructor
  · intro hp
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    change u=a at hu
    subst u
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    obtain ⟨hy,he⟩ := mem_zone.mp (mem_product.mp hp).2
    exact mem_image.mpr ⟨y,mem_zone.mpr ⟨mem_filter.mpr ⟨hy,hn⟩,he⟩,rfl⟩
  intro hp
  obtain ⟨z,hz,he⟩ := mem_image.mp hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨hz,hz'⟩ := mem_zone.mp hz
  obtain ⟨hz,hn⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨ha,mem_zone.mpr ⟨hz,hz'⟩⟩,hn⟩,rfl⟩

theorem misses_eq (A T : Finset ℂ) (S : Set ℂ) (t x : ℂ) :
    misses A T S t x = (bad A T S t x).card := by
  have hh : Set.MapsTo (@Prod.fst ℂ ℂ) ↑(bad A T S t x) ↑T :=
    fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise hh,Nat.cast_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [bad_fibre ha,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  rfl

theorem all_pairs (A T : Finset ℂ) (S : Set ℂ) (t x : ℂ) :
    (T.card:ℝ)*num A S t x = (good A T S t x).card+misses A T S t x := by
  rw [misses_eq,num,good,bad,←Nat.cast_add,←Nat.cast_mul,←card_product,
    card_filter_add_card_filter_not]

theorem total_misses (h : Cover K u ρ D c m T) {e : ℕ}
    (hs : ∀ a∈T, Step A e (t*a)) :
    (∑ x∈A, misses A T h.S t x / num A h.S t x) ≤ (T.card:ℝ)*D*e := by
  simp only [misses,Finset.sum_div]
  rw [sum_comm]
  have hu (a : ℂ) (ha : a∈T) :=
    (total_ratio h A (failed A (t*a)) t h.wide).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (failed_small (hs a ha))) (Nat.cast_nonneg D))
  exact (sum_le_sum hu).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_assoc])

end Directions.Critical.ComplexGap.Mixed.Neigh
