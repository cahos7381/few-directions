module

public import Addenda.Configurations.Bands28Binary

/-!
# Rotation periods of the binary choices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}

def PeriodOne (k : ℕ) (A : Finset ℂ) : Prop :=
  ∀ c∈roots k, (∀ x∈A, c*x∈A) → c=1

/-- Binary words, with the circular order of the positions fixed. -/
def primitiveWords (k : ℕ) :=
  (roots k).powerset.filter (PeriodOne k)

theorem sub_inverse (hc : c≠0) (ht : ∀ x∈X, c*x∈X) :
    ∀ x∈X, c⁻¹*x∈X := by
  intro x hx
  have ht' : shift c X=X :=
    eq_of_subset_of_card_le (image_subset_iff.mpr ht) (by rw [shift_size hc])
  obtain ⟨y,hy,he⟩ := mem_shift.mp (ht'.symm.subset hx)
  rwa [←he,inv_mul_cancel_left₀ hc]

theorem Choice.stabilizer (s : Choice Y k d) (ht : ∀ x∈Y, c*x∈Y) :
    c∈roots k := by
  obtain ⟨x,hx⟩ := card_pos.mp (s.positive.trans_eq s.size.symm)
  have hu : c∈roots (2*k) := by
    have ht' := mul_mem_roots s.pos (s.sub (ht x hx)) (inv_mem_roots s.pos (s.sub hx))
    rwa [mul_assoc,mul_inv_cancel₀ (unit_ne (s.unit _ hx)),mul_one] at ht'
  have hp := mul_mem_roots s.pos hu s.omitted
  have ha := (s.missing hp).mpr
    (by rwa [mul_div_cancel_right₀ _ (unit_ne (roots_unit s.pos s.omitted))])
  have he := (show Choice Y k (c*d) from ⟨s.positive,hp,s.sub,s.size,ha⟩).sign
  rw [mul_pow,s.sign,mul_neg,mul_one,neg_inj] at he
  exact (mem_roots s.positive).mpr he

theorem decode_invariant (hk : 0<k) (hc : c∈roots k)
    (ht : ∀ x∈X, c*x∈X) : ∀ x∈decode k d X, c*x∈decode k d X := by
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · exact mem_union_left _ (ht x hx)
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  have hc' := unit_ne (roots_unit hk hc)
  have he : c⁻¹*z∈roots k \ X := mem_sdiff.mpr
    ⟨mul_mem_roots hk (inv_mem_roots hk hc) hz,fun h => hn (by
      simpa only [mul_inv_cancel_left₀ hc'] using ht _ h)⟩
  exact mem_union_right _ (mem_image.mpr ⟨_,he,by
    rw [div_eq_mul_inv,mul_inv,inv_inv,div_eq_mul_inv];ring⟩)

theorem decode_rigid (hk : 0<k) (hd : d^k=-1) (hs : X⊆roots k) :
    RigidChoice (decode k d X) ↔ X∈primitiveWords k := by
  rw [primitiveWords,mem_filter,mem_powerset]
  refine ⟨fun h => ⟨hs,fun c hc he => h _ (decode_invariant hk hc he)⟩,?_⟩
  intro h c he
  have hc := (choosing hk hd hs).stabilizer he
  exact h.2 c hc fun x hx => (read_bit hk hd (mul_mem_roots hk hc (hs hx))).mp
    (he x (mem_union_left _ hx))

theorem hole_odd (hk : 0<k) (hd : d∈roots (2*k)) : Odd (hole k d).card := by
  have := hole_size hk hd
  exact ⟨k-1,by omega⟩

theorem decode_bijection (hk : 0<k) (hd : d^k=-1) :
    catalogue (hole k d) = (primitiveWords k).image (decode k d) := by
  ext Y
  rw [in_catalogue (hole_unit hk _) (hole_odd hk (double_root hk hd)),solution_hole hk hd,
    mem_image]
  constructor
  · rintro ⟨s,hr⟩
    exact ⟨encode k Y,(decode_rigid hk hd (X:=encode k Y) inter_subset_right).mp
      (by rw [s.decoded];exact hr),s.decoded⟩
  rintro ⟨X,hx,rfl⟩
  have ht := mem_powerset.mp (mem_filter.mp hx).1
  exact ⟨choosing hk hd ht,(decode_rigid hk hd ht).mpr hx⟩

theorem decoded_count (hk : 0<k) (hd : d^k=-1) :
    (catalogue (hole k d)).card = (primitiveWords k).card := by
  rw [decode_bijection hk hd,card_image_of_injOn]
  intro X hx Y hy he
  have ht := congrArg (encode k) he
  rwa [encoded hk hd (mem_powerset.mp (mem_filter.mp hx).1),
    encoded hk hd (mem_powerset.mp (mem_filter.mp hy).1)] at ht

end Bands
end Directions
