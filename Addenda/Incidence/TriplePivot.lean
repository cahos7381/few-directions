module

public import Addenda.Incidence.TripleOrient

/-!
# An exceptional quadrangle has at most one cancelling vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Triple

open Atoms Frequency

variable {K : ℕ} {i j : Mark} {S T : Finset Mark} {f g : ℂ}

structure Scene (O A X : Finset ℂ) (u : ℂ) (h : ℕ) : Prop where
  pair : Pair O A u (-u)
  large : 7 ≤ A.card
  pos : 0 < h
  even : Even h
  sub : A ⊆ roots h
  old : code u ∈ roots h
  mem : X ∈ remainder A u

def pivot (X : Finset ℂ) (p x : ℂ) := mass p (productOf X) x = 0

namespace Scene

variable (q : Scene O A X u h)
include q

theorem subset : X ⊆ A := (mem_rem.mp q.mem).1
theorem poly : X ⊆ roots h := q.subset.trans q.sub
theorem size : X.card = 4 := (mem_rem.mp q.mem).2.1
theorem whole : moment X (code u) (productOf X) = 0 := q.pair.whole (by have := q.large;omega) q.mem

theorem nz (hx : x ∈ X) : x ≠ 0 := unit_ne (roots_unit q.pos (q.poly hx))

theorem code_nz : code u ≠ 0 := unit_ne (roots_unit q.pos q.old)

theorem part (hb : B ⊆ X) (hc : B.card = 2) : moment B (code u) (productOf X) ≠ 0 :=
  q.pair.part (by have := q.large;omega) q.mem hb hc

theorem pair_ne (hx : x ∈ X) (hy : y ∈ X) (hd : x ≠ y) :
    mass (code u) (productOf X) x + mass (code u) (productOf X) y ≠ 0 := by
  have hf := q.part (insert_subset hx (singleton_subset_iff.mpr hy)) (card_pair hd)
  rwa [←aggregate,sum_insert (by simpa using hd),sum_singleton] at hf

theorem unique (hx : x ∈ X) (hy : y ∈ X) (hp : pivot X (code u) x) (hr : pivot X (code u) y) :
    x = y := by
  by_contra hd
  exact q.pair_ne hx hy hd (by unfold pivot at *;rw [hp,hr,add_zero])

theorem reduce (hx : x ∈ X) (hp : pivot X (code u) x) :
    moment (X.erase x) (code u) (productOf X) = 0 := by
  have he := q.whole
  unfold pivot at hp
  rwa [←aggregate,←add_sum_erase _ _ hx,hp,zero_add,aggregate] at he

theorem four (hn : ∀ x ∈ X, ¬pivot X (code u) x) :
    Block X (code u) (productOf X) h 210 := by
  refine ⟨q.pos,by left;rw [q.size];exact small_cover,q.poly,q.old,products q.pos q.poly,q.whole,?_⟩
  intro B hb he hv
  have hm := card_le_card hb
  have ht := q.size
  have hh := card_pos.mpr he
  by_cases h₁ : B.card = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h₁
    rw [←aggregate,sum_singleton] at hv
    exact (hn a (hb (mem_singleton_self _)) hv).elim
  by_cases h₂ : B.card = 2
  · exact (q.part hb h₂ hv).elim
  by_cases h₃ : B.card = 3
  · obtain ⟨a,ha⟩ := card_eq_one.mp (show (X \ B).card = 1 by rw [card_sdiff_of_subset hb];omega)
    have hi := sum_sdiff (f := mass (code u) (productOf X)) hb
    rw [ha,sum_singleton,aggregate,aggregate,hv,q.whole,add_zero] at hi
    exact (hn a (sdiff_subset (ha.symm ▸ mem_singleton_self a)) hi).elim
  exact eq_of_subset_of_card_le hb (by omega)

theorem three (hx : x ∈ X) (hp : pivot X (code u) x) :
    Block (X.erase x) (code u) (productOf X) h 30 := by
  have hc : (X.erase x).card = 3 := by rw [card_erase_of_mem hx,q.size]
  refine ⟨q.pos,?_,(erase_subset ..).trans q.poly,q.old,products q.pos q.poly,q.reduce hx hp,?_⟩
  · left
    rw [hc]
    have ht : ∀ i : Fin 7, (i:ℕ).Prime → (i:ℕ) ∣ 30 := by decide
    exact fun r hr hn => ht ⟨r,by omega⟩ hr
  intro B hb he hv
  have hm := card_le_card hb
  have hh := card_pos.mpr he
  by_cases h₁ : B.card = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h₁
    rw [←aggregate,sum_singleton] at hv
    obtain ⟨hne,ha⟩ := mem_erase.mp (hb (mem_singleton_self a))
    exact (hne (q.unique ha hx hv hp)).elim
  by_cases h₂ : B.card = 2
  · exact (q.part (hb.trans (erase_subset ..)) h₂ hv).elim
  exact eq_of_subset_of_card_le hb (by omega)

end Scene

end Triple

end Trace

end Directions
