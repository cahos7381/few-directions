/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.ClassCount

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {C : Class x L} {Q F : ℤ → ℂ}

theorem collinear (hx : Drawn x) (hQ : Set.InjOn Q (Tail.axis m))
    (hr : Rich.Reads (Tail.axis m) Q F ((system B).timeOf x))
    (hP : ∀ p ∈ P, p.val ∈ Tail.axis m) (hC : C ∈ classes P J) :
    Collinear ℝ (picture Q C : Set ℂ) := by
  obtain ⟨_,p,hp,he,q,hq,hj⟩ := shape hC
  have h₀ : Q p ∈ (picture Q C : Set ℂ) :=
    mem_image.mpr ⟨p,by rw [he]; exact pocket_iff.mpr ⟨hp,.inl rfl⟩,rfl⟩
  rw [collinear_iff_of_mem h₀]
  refine ⟨Q q-Q p,?_⟩
  intro z hz
  obtain ⟨r,hzr,rfl⟩ := mem_image.mp hz
  have hr' := inside hC hzr
  rw [he] at hzr
  rcases (pocket_iff.mp hzr).2 with rfl|hpr
  · exact ⟨0,by simp⟩
  have hn : p.val ≠ r.val := (system B).swap_ne hpr
  have hn' : p.val ≠ q.val := (system B).swap_ne hj
  have hc : code (Q r-Q p) = code (Q q-Q p) := by
    rw [hr (hP _ hp) (hP _ hr') hn,hr (hP _ hp) (hP _ hq) hn',
      hx.single.timeOf_eq hpr,hx.single.timeOf_eq hj]
  obtain ⟨d,hd⟩ := (code_eq_iff (sub_ne_zero.mpr (hQ.ne (hP _ hp) (hP _ hr') hn).symm)
    (sub_ne_zero.mpr (hQ.ne (hP _ hp) (hP _ hq) hn').symm)).mp hc
  exact ⟨d,by change Q r = _ + Q p; rw [hd,sub_add_cancel]⟩

def mass (P : Finset (people x L)) (J : Finset ℤ) : ℕ :=
  Rich.Witness.weight (classes P J) Prod.snd

def moment (P : Finset (people x L)) (J : Finset ℤ) : ℕ :=
  ∑ C ∈ classes P J, C.2.card^2

theorem square_bound (hx : Drawn x) (hQ : Set.InjOn Q (Tail.axis m))
    (hr : Rich.Reads (Tail.axis m) Q F ((system B).timeOf x))
    (hP : ∀ p ∈ P, p.val ∈ Tail.axis m)
    (hN : LineBound ((Tail.axis m).image Q) n) (hK : 0 < K) (J : Finset ℤ) :
    K * moment P J ≤ K*(K * mass P J) + 9*K*n*(2*m+1) + 1152*(2*m+1)^2 := by
  have hs (C : Class x L) (hc : C ∈ classes P J) : picture Q C ⊆ (Tail.axis m).image Q := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (hP _ (inside hc hp))
  have h₁ := squares (picture_separated hx hQ hP J) hs (fun _ => collinear hx hQ hr hP) hK
  have h₂ := Rich.richPairs_size hN hK
  rw [card_image_of_injOn hQ,Tail.size_axis] at h₂
  have h₃ : (∑ C ∈ classes P J, (picture Q C).card^2) = moment P J :=
    sum_congr rfl fun _ hC => congrArg (·^2) (picture_size hQ hP hC)
  have h₄ : Rich.Witness.weight (classes P J) (picture Q) = mass P J :=
    sum_congr rfl fun _ hC => picture_size hQ hP hC
  rw [h₃,h₄] at h₁
  linarith only [Nat.mul_le_mul_left K h₁,h₂]

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
