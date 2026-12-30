module

public import Addenda.Limits.TraceOrderPower

/-!
# Exact orders of marked realizations coincide with primitive denominators
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Frequency

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
  {n m i j k l h N J M : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {R : Finset ℂ → Prop} {ι : Type} {a : ι} {f : ι → ℝ}

theorem indexed_exact {v : A → ℤ} (hn : 0<N)
    (hu : UnitSet (A.image U)) (ho : 1∈A.image U) (ha : 5≤(A.image U).card)
    (hb : ∀ i : A,U i=Copy.point (fractions N v i)) :
    ExactOrder (A.image U) N ↔ primitive N v := by
  constructor
  · intro he J hj
    rcases J.eq_zero_or_pos with rfl|ht
    · exact dvd_zero _
    exact (he.2 J ht).mp ((indexed_powers hn ht hu ho ha hb).mpr hj)
  intro hp
  refine ⟨hn,fun J hj => ?_⟩
  rw [indexed_powers hn hj hu ho ha hb]
  refine ⟨hp J,fun hd i => dvd_mul_of_dvd_left ?_ _⟩
  exact_mod_cast hd

theorem read_grid (hu : UnitSet A) (hn : 0<N) (hh : A⊆roots N) :
    ∃ v : A → ℤ,angles A=fractions N v := by
  have h (i : A) : ∃ b : ℤ,angles A i=(b:ℝ)/N := by
    have h₁ := (mem_roots hn).mp (hh i.property)
    rw [←read_angle hu,point_pow,point_integer] at h₁
    obtain ⟨b,hb⟩ := h₁
    exact ⟨b,by rw [eq_div_iff (by positivity),mul_comm];exact hb⟩
  choose v hv using h
  exact ⟨v,funext hv⟩

theorem marked_spectrum (hu : UnitSet A) (ho : 1∈A) (ha : 5≤A.card)
    (he : ExactOrder A N) :
    N∈AngleSieve.spectrum (anchor ho) (angles A) := by
  have hf := (he.2 _ he.1).mpr (dvd_refl _)
  have hr : A⊆roots N := fun x hx => (mem_roots he.1).mpr ((all_powers hu ho ha he.1).mp hf x hx)
  obtain ⟨v,hv⟩ := read_grid hu he.1 hr
  have h₀ := (Ranging.normal ho).1
  rw [hv,fractions,div_eq_zero_iff] at h₀
  have hn : (N:ℝ)≠0 := by exact_mod_cast he.1.ne'
  refine ⟨v,⟨he.1,by exact_mod_cast (h₀.resolve_right hn),by rw [hv];exact fun _ _ _ _ _ _ => Iff.rfl⟩,?_⟩
  have hb (i : A) : id i.val=Copy.point (fractions N v i) := by rw [←hv,read_angle hu];rfl
  have ht := indexed_exact he.1 (by simpa using hu : UnitSet (A.image id))
    (by simpa) (by simpa) hb
  exact ht.mp (by simpa)

end Turn.Frequency

end Directions
