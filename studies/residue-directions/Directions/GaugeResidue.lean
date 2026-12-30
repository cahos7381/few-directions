/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.PlaceDegree
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The residue field attached to a discrete gauge

All reductions outside the valuation ring are assigned zero. Every
arithmetic lemma explicitly checks integrality of its arguments.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.LocalHasse.Gauge
open Directions.MarkedSlope

variable {F : Type*} [Field F] (V : Gauge F) {u v : F}

theorem ge_one : V.ge 0 1 := Or.inr V.ord_one.ge

def integers : Subring F where
  carrier := {x | V.ge 0 x}
  add_mem' := V.ge_add
  zero_mem' := V.ge_zero _
  neg_mem' := V.ge_neg
  one_mem' := V.ge_one
  mul_mem' := fun ha hb => V.ge_mul ha hb

def maximal : Ideal V.integers where
  carrier := {x | V.ge 1 x.val}
  zero_mem' := V.ge_zero _
  add_mem' := V.ge_add
  smul_mem' := fun a _ hx => by
    change V.ge 1 (a.val * _)
    simpa using V.ge_mul (show V.ge 0 a.val from a.property) hx

theorem unit_of_not_small (h : V.ge 0 u) (hu : ¬V.ge 1 u) : UnitAt V u := by
  have hn : u ≠ 0 := fun he => hu (Or.inl he)
  have hv := V.le_ord h hn
  exact ⟨hn,by by_contra hh; exact hu (Or.inr (by omega))⟩

theorem ord_inv (hu : u ≠ 0) : V.ord u⁻¹ = -V.ord u := by
  have hh := V.mul (inv_ne_zero hu) hu
  rw [inv_mul_cancel₀ hu,V.ord_one] at hh
  omega

theorem ord_div (hu : u ≠ 0) (hv : v ≠ 0) : V.ord (u/v) = V.ord u - V.ord v := by
  rw [div_eq_mul_inv,V.mul hu (inv_ne_zero hv),V.ord_inv hv,sub_eq_add_neg]

instance maximal_isMaximal : V.maximal.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_,?_⟩
  · exact (show UnitAt V (1:F) from ⟨one_ne_zero,V.ord_one⟩).outside
  intro J x _ hx hj
  have hu := V.unit_of_not_small (show V.ge 0 x.val from x.property) hx
  have hv : V.ge 0 x.val⁻¹ := Or.inr (by rw [V.ord_inv hu.1,hu.2,neg_zero])
  let y : V.integers := ⟨x.val⁻¹,hv⟩
  have he : y * x = 1 := Subtype.ext (inv_mul_cancel₀ hu.1)
  rw [← he]
  exact J.mul_mem_left _ hj

abbrev residue := V.integers ⧸ V.maximal

noncomputable instance residueField : Field V.residue := Ideal.Quotient.field V.maximal

def red (x : F) : V.residue :=
  if h : V.ge 0 x then Ideal.Quotient.mk V.maximal ⟨x,h⟩ else 0

theorem red_of_ge (hu : V.ge 0 u) : V.red u = Ideal.Quotient.mk V.maximal ⟨u,hu⟩ := by
  simp only [red,dite_eq_left hu]

theorem red_zero : V.red 0 = 0 := by
  rw [V.red_of_ge (V.ge_zero 0)]
  exact map_zero (Ideal.Quotient.mk V.maximal)

theorem red_one : V.red 1 = 1 := by
  rw [V.red_of_ge V.ge_one]
  exact map_one (Ideal.Quotient.mk V.maximal)

theorem red_sub (hu : V.ge 0 u) (hv : V.ge 0 v) :
    V.red (u-v) = V.red u - V.red v := by
  rw [V.red_of_ge (V.ge_sub hu hv),V.red_of_ge hu,V.red_of_ge hv]
  exact map_sub (Ideal.Quotient.mk V.maximal) (⟨u,hu⟩ : V.integers) ⟨v,hv⟩

theorem red_add (hu : V.ge 0 u) (hv : V.ge 0 v) :
    V.red (u+v) = V.red u + V.red v := by
  rw [V.red_of_ge (V.ge_add hu hv),V.red_of_ge hu,V.red_of_ge hv]
  exact map_add (Ideal.Quotient.mk V.maximal) (⟨u,hu⟩ : V.integers) ⟨v,hv⟩

theorem red_mul (hu : V.ge 0 u) (hv : V.ge 0 v) :
    V.red (u*v) = V.red u * V.red v := by
  rw [V.red_of_ge (V.ge_mul hu hv),V.red_of_ge hu,V.red_of_ge hv]
  exact map_mul (Ideal.Quotient.mk V.maximal) (⟨u,hu⟩ : V.integers) ⟨v,hv⟩

theorem red_nat (n : ℕ) : V.red (n:F) = (n:V.residue) := by
  induction n with
  | zero => simp [V.red_zero]
  | succ n ih => rw [Nat.cast_succ,V.red_add (V.ge_natCast _) V.ge_one,ih,V.red_one,Nat.cast_succ]

theorem red_zero_iff (hu : V.ge 0 u) : V.red u = 0 ↔ V.ge 1 u := by
  rw [V.red_of_ge hu]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem red_eq (hu : V.ge 0 u) (hv : V.ge 0 v) :
    V.red u = V.red v ↔ V.ge 1 (u-v) := by
  rw [← sub_eq_zero,← V.red_sub hu hv,V.red_zero_iff (V.ge_sub hu hv)]

theorem unit_iff (hu : V.ge 0 u) : UnitAt V u ↔ V.red u ≠ 0 :=
  ⟨fun h he => h.outside ((V.red_zero_iff hu).mp he),
    fun h => V.unit_of_not_small hu (fun he => h ((V.red_zero_iff hu).mpr he))⟩

theorem unit_sub_iff (hu : V.ge 0 u) (hv : V.ge 0 v) :
    UnitAt V (u-v) ↔ V.red u ≠ V.red v := by
  rw [V.unit_iff (V.ge_sub hu hv),V.red_sub hu hv,sub_ne_zero]

theorem red_representative (a : V.residue) : ∃ u : F, V.ge 0 u ∧ V.red u = a := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨u,u.property,V.red_of_ge u.property⟩

theorem two [CharZero F] {p e : ℕ} (hp : Place V p e) (h : (2:V.residue) = 0) : p = 2 := by
  by_contra hn
  have hh : ¬ p ∣ 2 := fun hd => hn ((Nat.prime_dvd_prime_iff_eq hp.prime Nat.prime_two).mp hd)
  have hv := hp.value
  have he := hp.positive
  have hu : UnitAt V ((2:ℕ):F) := ⟨Nat.cast_ne_zero.mpr (by decide),
    V.ord_coprime hp.prime (by omega) _ hh⟩
  have hx := (V.unit_iff (V.ge_natCast 2)).mp hu
  rw [V.red_nat] at hx
  simp [h] at hx

end Directions.LocalHasse.Gauge
