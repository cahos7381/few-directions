/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfShift

/-!
# Twenty-three old fan vertices on two layers
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Resonance
open _root_.Directions.Chord

variable {k h : ℕ} {w v p z : ℂ}

def old (h : ℕ) (z p : ℂ) :=
  (pair h z).filter (fun x => fan p x∈codes (pair h z))

theorem mixed (f : Full h z) (g : Wheel.Valid h p) {x y : ℂ}
    (hx : x∈roots h) (hy : y∈roots h) (hc : Through p x (z*y)) :
    x∈old h z p ∧ z*y∈old h z p := by
  have ha : x∈pair h z := mem_union_left _ hx
  have hb : z*y∈pair h z := mem_union_right _ (mem_image_of_mem _ hy)
  have hd : -(x*(z*y)) ∈ codes (pair h z) := by
    rw [f.directions]
    refine mem_union_left _ (mem_union_right _ ?_)
    rw [mem_layer f.pos f.nz,f.even.neg_pow,mul_pow,mul_pow,(mem_roots f.pos).mp hx,
      (mem_roots f.pos).mp hy,mul_one,one_mul]
  constructor
  · rw [old,mem_filter,hc.fan_eq (f.unit _ ha) g.off]
    exact ⟨ha,hd⟩
  rw [old,mem_filter,hc.swap.fan_eq (f.unit _ hb) g.off,mul_comm (z*y)]
  exact ⟨hb,hd⟩

theorem single (f : Full h z) (g : Wheel.Valid h p) {x y : ℂ}
    (hx : x∈roots h) (hy : y∈roots h) (hc : Through p x (z^2*y)) :
    x∈old h z p := by
  rw [old,mem_filter,hc.fan_eq (roots_unit f.pos hx) g.off,f.directions]
  refine ⟨mem_union_left _ hx,mem_union_right _ ?_⟩
  rw [mem_layer f.pos (pow_ne_zero 2 f.nz),f.even.neg_pow,mul_pow,mul_pow,
    (mem_roots f.pos).mp hx,(mem_roots f.pos).mp hy,mul_one,one_mul]

def first : Finset ℕ := {1,9,13,17,5}
def second : Finset ℕ := {0,6,7,9}

theorem mixed_hits (hw : IsPrimitiveRoot w 60) (hk : 0<k) :
    first.image ((w^3)^·) ∪ second.image (fun i => shift (w^3)*(w^3)^i) ⊆
    old (60*k) (shift (w^3)) (pole (w^3)) := by
  have hv : IsPrimitiveRoot (w^3) 20 := hw.pow (by decide) (by decide)
  have m := power_mem hv hk
  have f := full hw hk
  have g := valid hw hk
  have h₁ := mixed f g (m 1) (m 0)
    (by rw [pow_zero,mul_one,pow_one];exact through_partner (hv.norm'_eq_one (by decide)) g.off)
  have h₉ := mixed f g (m 9) (m 6) (chord9 hv g.off (real hw))
  have h₁₃ := mixed f g (m 13) (m 7) (chord13 hv g.off (real hw))
  have h₁₇ := mixed f g (m 17) (m 9) (chord17 hv g.off (real hw))
  have h₅ := single f g (m 5) (m 11) (chord5 hv g.off (real hw))
  refine union_subset (image_subset_iff.mpr ?_) (image_subset_iff.mpr ?_)
  · intro i hi
    simp only [first,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact h₁.1
    · exact h₉.1
    · exact h₁₃.1
    · exact h₁₇.1
    exact h₅
  intro i hi
  simp only [second,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact h₁.2
  · exact h₉.2
  · exact h₁₃.2
  exact h₁₇.2

theorem savings (hw : IsPrimitiveRoot w 60) (hk : 0<k) :
    23 ≤ (old (60*k) (shift (w^3)) (pole (w^3))).card := by
  have hv : IsPrimitiveRoot (w^3) 20 := hw.pow (by decide) (by decide)
  have f := full hw hk
  have g := valid hw hk
  have he : Wheel.ends (60*k) (pole (w^3)) ⊆ old (60*k) (shift (w^3)) (pole (w^3)) := by
    intro x hx
    have hy := (mem_filter.mp hx).1
    rw [old,mem_filter,f.directions]
    exact ⟨mem_union_left _ hy,mem_union_left _ (mem_union_left _ ((g.end_iff hy).mp hx))⟩
  have ha : ∀ i∈first, i<20 := by decide
  have hb : ∀ i∈second, i<20 := by decide
  have ho : ∀ i∈first, Odd i := by decide
  have hi : Set.InjOn ((w^3)^·) ↑first := fun _ h _ h' => hv.pow_inj (ha _ h) (ha _ h')
  have hj : Set.InjOn (fun i => shift (w^3)*(w^3)^i) ↑second :=
    fun _ h _ h' e => hv.pow_inj (hb _ h) (hb _ h') (mul_left_cancel₀ f.nz e)
  have hd : Disjoint (Wheel.ends (60*k) (pole (w^3))) (first.image ((w^3)^·)) := by
    refine disjoint_left.mpr (fun x hx h => ?_)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact power_out hv (ho _ hi) (pure hw hk hx)
  have hd' : Disjoint (Wheel.ends (60*k) (pole (w^3)) ∪ first.image ((w^3)^·))
      (second.image (fun i => shift (w^3)*(w^3)^i)) :=
    (roots_disjoint_layer f.pos f.nz f.different).mono
      (union_subset (filter_subset ..) (image_subset_iff.mpr (fun i _ => power_mem hv hk i)))
      (image_subset_iff.mpr (fun i _ => mem_image_of_mem _ (power_mem hv hk i)))
  have ht := card_le_card (union_subset he (mixed_hits hw hk))
  rw [←union_assoc,card_union_of_disjoint hd',card_union_of_disjoint hd,
    cardinal hw hk,card_image_of_injOn hi,card_image_of_injOn hj,
    show first.card=5 by decide,show second.card=4 by decide] at ht
  exact ht

theorem count (hw : IsPrimitiveRoot w 60) (hk : 0<k) :
    (lines (figure (60*k) (shift (w^3)) (pole (w^3)))).card + 23 ≤ 5*(60*k) := by
  have h := savings hw hk
  unfold old at h
  exact (Nat.add_le_add_left h _).trans_eq ((full hw hk).count_identity (valid hw hk))

end Resonance
end HalfFan

end Directions.BandGap.Lift

