module

public import Addenda.Configurations.AxisPowers

/-!
# The new-axis correction has an absolute bound, even on all vertices together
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

namespace Atoms

variable {S T : Finset Mark} {i j f g : Mark} {K : ℕ}


open Frequency

theorem vertex_bound (g : Ref h K (code u) Y v) (q : Pair O A u (-u))
    (ha : 5 ≤ A.card) (he : Even h) (hr : A ⊆ roots h) (hp : code u ∉ roots h) :
    (vertices A u).card ≤ 2*K*((4*Y.card^2+1)^7)^2 := by
  let D := shifts K Y v
  have hf (x) (hx : x ∈ vertices A u) : x^(2*K) ∈ targets (reach D 7) := by
    obtain ⟨X,hX,hm⟩ := mem_biUnion.mp hx
    exact vertex g (regular q ha hX g.pos he hr hp) ((mem_rem.mp hX).1.trans hr) hm
  refine (card_le_mul_card_image_of_maps_to hf (2*K) ?_).trans
    (Nat.mul_le_mul_left _ ((targets_size ..).trans (Nat.pow_le_pow_left
      ((reach_size D 7).trans (Nat.pow_le_pow_left (shift_size K Y v) 7)) 2)))
  exact fun z _ => fibres (Nat.mul_pos (by decide) g.kp)
    (fun hz => q.zero (vertices_sub _ _ hz)) z

theorem restricted (g : Ref h K (code u) Y v) (q : Pair O A u (-u))
    (ha : 7 ≤ A.card) (hr : A ⊆ roots h) :
    (remainder A u).card ≤ (vertices A u).card * (cap K Y.card * (2*cap K Y.card)) := by
  choose! f hf hs ht using fun X (hX : X ∈ remainder A u) => g.route q (by omega) hr hX
  refine (card_le_card_of_injOn f ?_ ?_).trans (path_bound (v := v) g.kp)
  · intro X hx
    have hm : (f X).1 ∈ vertices A u :=
      mem_biUnion.mpr ⟨X,hx,hs _ hx (mem_insert_self ..)⟩
    exact mem_sigma.mpr ⟨hm,(mem_sigma.mp (hf _ hx)).2⟩
  intro X hX Z hZ hh
  change f X = f Z at hh
  exact q.three ha hX hZ (hs _ hX) (hh.symm ▸ hs _ hZ) (ht _ hX)

theorem absolute (q : Pair O A u (-u)) (ha : 7 ≤ A.card) (hh : 0 < h)
    (he : Even h) (hr : A ⊆ roots h) (hp : code u ∉ roots h) :
    (vertices A u).card ≤ 10^37 ∧ (remainder A u).card ≤ 10^63 := by
  rcases (remainder A u).eq_empty_or_nonempty with e|⟨Y,hy⟩
  · simp [vertices,e]
  obtain ⟨hs,hc,_⟩ := mem_rem.mp hy
  have g : Ref h 200560490130 (code u) Y (productOf Y) :=
    ⟨hh,by decide,hs.trans hr,products hh (hs.trans hr),
      by rw [hc];exact full_cover,q.whole (by omega) hy,q.sum_ne (by omega) hy⟩
  have ht := vertex_bound g q (by omega) he hr hp
  have hu := (restricted g q ha hr).trans (Nat.mul_le_mul_right _ ht)
  rw [hc] at ht hu
  exact ⟨ht.trans (by decide),hu.trans (by decide)⟩

end Atoms

end Trace

end Directions
