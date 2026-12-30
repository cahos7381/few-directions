module

public import Addenda.Configurations.AxisCount
public import Directions.NearMinimum.TwinMotion

/-!
# Uniform linear bounds for the unpaired traces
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

namespace Frequency

variable {K : ℕ} {i j : ℂ × ℂ × Bool}

theorem full_cover : covers 200560490130 32 := by
  have ht : ∀ i : Fin 33, (i:ℕ).Prime → (i:ℕ) ∣ 200560490130 := by decide
  exact fun r hr hn => ht ⟨r,by omega⟩ hr

theorem small_cover : covers 210 8 := by
  have ht : ∀ i : Fin 9, (i:ℕ).Prime → (i:ℕ) ∣ 210 := by decide
  exact fun r hr hn => ht ⟨r,by omega⟩ hr

end Frequency

open Frequency

theorem Pair.linear (q : Pair O A u (-u)) (ha : 7 ≤ A.card)
    (hh : 0 < h) (hr : A ⊆ roots h) :
    (remainder A u).card ≤ 10^26*A.card := by
  rcases (remainder A u).eq_empty_or_nonempty with e|⟨Y,hy⟩
  · simp [e]
  obtain ⟨hs,hc,_⟩ := mem_rem.mp hy
  have g : Ref h 200560490130 (code u) Y (productOf Y) :=
    ⟨hh,by decide,hs.trans hr,products hh (hs.trans hr),
      by rw [hc];exact full_cover,q.whole (by omega) hy,q.sum_ne (by omega) hy⟩
  refine (g.count q ha hr).trans ?_
  rw [hc,mul_comm _ A.card]
  exact Nat.mul_le_mul_left _ (by decide)

theorem Pair.linear_old (q : Pair O A u (-u)) (ha : 7 ≤ A.card)
    (hh : 0 < h) (he : Even h) (hr : A ⊆ roots h) (hp : code u ∈ roots h) :
    (remainder A u).card ≤ 352800*A.card := by
  have g : Ref h 210 (code u) {1} (-(code u)) :=
    ⟨hh,by decide,singleton_subset_iff.mpr ((mem_roots hh).mpr (by simp)),Moving.neg_root hh he hp,
      by rw [card_singleton];exact small_cover,by simp [moment],by simp⟩
  refine (g.count q ha hr).trans ?_
  rw [card_singleton,mul_comm _ A.card]
  exact Nat.mul_le_mul_left _ (by decide)

theorem Pair.no_remainder (q : Pair O A u (-u)) (ha : 5 ≤ A.card)
    (hh : 0 < h) (hr : A ⊆ roots h) (hp : code u ∈ roots h) (ht : Nat.Coprime 3 h) :
    remainder A u = ∅ := by
  apply eq_empty_of_forall_notMem
  intro X hx
  obtain ⟨hs,hc,hf,hn⟩ := mem_rem.mp hx
  exact hn ((q.cube ha hh hr hp ht hs hc).mp hf)

end Trace

end Directions
