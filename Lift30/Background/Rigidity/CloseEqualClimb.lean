module

public import Lift30.Background.Rigidity.CloseEqualMultiply

/-!
# A unique terminal point and absence of internal cycles force a single arc
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin

open Turn.Neck Turn.Run


theorem Hop.root (h : Hop g N) (hn : 0<N) : g∈roots N := by
  obtain ⟨w,hw,hg⟩ := h.primitive hn
  rcases hg with rfl|rfl
  · exact (mem_roots hn).mpr hw.pow_eq_one
  exact power_root hn hw.pow_eq_one _

theorem Hop.project_ne (h : Hop g (2*r*d)) (hr : 2<r) (hd : 0<d) : (g^d)^2≠1 := by
  obtain ⟨w,hw,hg⟩ := h.primitive (by positivity)
  have hu := primitive_step hw (by omega) hd
  rcases hg with rfl|rfl
  · exact hu.pow_ne_one_of_pos_of_lt (by decide) (by omega)
  rw [←pow_mul w 2 d,mul_comm 2 d,pow_mul,←pow_mul]
  exact hu.pow_ne_one_of_pos_of_lt (by decide) (by omega)

theorem Pair.climb (f : Pair S r d δ) (h : Hop g (2*r*d))
    (hr : 2<r) (hv : v∈shadow S d) : ∃ k, Trek (shadow S d) v (g^d) k := by
  by_cases h₀ : v^2=1
  · apply trek_exists hv
    by_cases ha : v*g^d∈shadow S d
    · have hc : v*g^d∈choices S d := by
        apply choices_mem.mpr
        exact ⟨mem_image.mp ha,by rw [mul_pow,h₀,one_mul];exact h.project_ne hr f.pos⟩
      obtain ⟨k,hk⟩ := f.trip h hc
      exact ⟨1+k,by rw [pow_add,pow_one,←mul_assoc];exact hk.out⟩
    exact ⟨1,by rwa [pow_one]⟩
  exact f.trip h (choices_mem.mpr ⟨mem_image.mp hv,h₀⟩)

theorem one_trail (hw : w≠0) (ht : ∀ x∈T, ∃ k, Trek T x w k)
    (hs : breaks T w={c}) : T=shift c (arc w⁻¹ T.card) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨k,hk⟩ := ht x hx
    have ha := hk.last
    rw [hs,mem_singleton] at ha
    have hb := card_le_card hk.inside
    rw [hk.length] at hb
    have := hk.pos
    refine mem_shift.mpr ⟨_,mem_arc.mpr ⟨k-1,by omega,rfl⟩,?_⟩
    rw [←ha,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hw),mul_one]
  exact card_image_le.trans (card_image_le.trans (card_range T.card).le)

theorem Pair.single (f : Pair S r d δ) (h : Hop g (2*r*d)) (hr : 2<r)
    (hu : (breaks S g).card<2*d) :
    ∃ c, shadow S d=shift c (arc (g^d)⁻¹ (r+1)) := by
  have hb := (f.multiply (h.root f.hp)).trans_lt hu
  have hs := lt_of_mul_lt_mul_right hb (Nat.zero_le d)
  obtain ⟨v,hv⟩ := f.chosen (by omega)
  obtain ⟨k,hk⟩ := f.trip h hv
  have : 0<(breaks (shadow S d) (g^d)).card := card_pos.mpr ⟨_,hk.last⟩
  obtain ⟨c,hc⟩ := card_eq_one.mp (show (breaks (shadow S d) (g^d)).card=1 by omega)
  have hl := one_trail (pow_ne_zero d (h.ne f.hp)) (fun _ hx => f.climb h hr hx) hc
  rw [f.shadow_size] at hl
  exact ⟨_,hl⟩

end Turn.Rim

end Directions
