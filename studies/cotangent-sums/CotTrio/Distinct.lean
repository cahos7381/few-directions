/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.Cyclotomic

/-!
# Recovering the primitive parameter from the three chords
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cotangent
open Chord Polar

variable {p x y z w t u v : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace Trio

theorem first_mem (D : Table h) (hw : IsPrimitiveRoot w h) (hs : D.equal w)
    (E : Table n) (hu : IsPrimitiveRoot u n) (ht : E.equal u)
    (he : D.number w = E.number u) : edge w D.a ∈ E.pattern u := by
  have hh : (E.pattern u : Set (Finset ℂ)) = (D.pattern w : Set (Finset ℂ)) := by
    rw [← (D.exact_table hw hs).2,← (E.exact_table hu ht).2,he]
  rw [←mem_coe,hh,mem_coe]
  exact mem_insert_self _ _

theorem coordinates (D : Table h) (hu : IsPrimitiveRoot u h)
    (hV : V ∈ D.pattern u) (hx : x ∈ V) : x^h=1 := by
  simp only [Table.pattern,mem_insert,mem_singleton] at hV
  rcases hV with rfl|rfl|rfl <;>
    simp only [edge,mem_insert,mem_singleton] at hx <;>
    rcases hx with rfl|rfl <;> exact powers hu _

theorem all_entries (D : Table h) (hV : V∈D.pattern u) (hx : x∈V) :
    x=u^D.a.1 ∨ x=u^D.a.2 ∨ x=u^D.b.1 ∨ x=u^D.b.2 ∨ x=u^D.c.1 ∨ x=u^D.c.2 := by
  simp only [Table.pattern,mem_insert,mem_singleton] at hV
  rcases hV with rfl|rfl|rfl <;> simp only [edge,mem_insert,mem_singleton] at hx <;> tauto

theorem entry (D : Table h) (hw : IsPrimitiveRoot w h) (hs : D.equal w)
    (E : Table n) (hu : IsPrimitiveRoot u n) (ht : E.equal u)
    (he : D.number w = E.number u) :
    w^D.a.1=u^E.a.1 ∨ w^D.a.1=u^E.a.2 ∨ w^D.a.1=u^E.b.1 ∨ w^D.a.1=u^E.b.2 ∨
    w^D.a.1=u^E.c.1 ∨ w^D.a.1=u^E.c.2 :=
  all_entries E (first_mem D hw hs E hu ht he) (mem_insert_self _ _)

theorem rule_out (hw : IsPrimitiveRoot w h) (hu : IsPrimitiveRoot u n)
    (j m : ℕ) (ha : ¬ h∣m) (hb : n∣j*m) (he : w=u^j) : False := by
  apply ha
  rw [← hw.pow_eq_one_iff_dvd,he,←pow_mul,hu.pow_eq_one_iff_dvd]
  exact hb

theorem inject_A (hw : IsPrimitiveRoot w 18) (hu : IsPrimitiveRoot u 18)
    (he : A.number w = A.number u) : w=u := by
  have h := entry A hw (equal_A hw) A hu (equal_A hu) he
  simp only [A,pow_one] at h
  rcases h with h|h|h|h|h|h
  · exact h
  · exact (rule_out hw hu 16 9 (by decide) (by decide) h).elim
  · exact (rule_out hw hu 2 9 (by decide) (by decide) h).elim
  · exact (rule_out hw hu 8 9 (by decide) (by decide) h).elim
  · exact (rule_out hw hu 3 6 (by decide) (by decide) h).elim
  exact (rule_out hw hu 4 9 (by decide) (by decide) h).elim

theorem inject_B (hw : IsPrimitiveRoot w 30) (hu : IsPrimitiveRoot u 30)
    (he : B.number w = B.number u) : w=u := by
  have h := entry B hw (equal_B hw) B hu (equal_B hu) he
  simp only [B,pow_one] at h
  rcases h with h|h|h|h|h|h
  · exact h
  · exact (rule_out hw hu 28 15 (by decide) (by decide) h).elim
  · exact (rule_out hw hu 2 15 (by decide) (by decide) h).elim
  · exact (rule_out hw hu 14 15 (by decide) (by decide) h).elim
  · exact (rule_out hw hu 3 10 (by decide) (by decide) h).elim
  exact (rule_out hw hu 5 6 (by decide) (by decide) h).elim

theorem disjoint_A (hw : IsPrimitiveRoot w 18) (E : Table 30)
    (hu : IsPrimitiveRoot u 30) (ht : E.equal u) : A.number w ≠ E.number u := by
  intro he
  have h := coordinates E hu (first_mem A hw (equal_A hw) E hu ht he) (mem_insert_self _ _)
  simp only [A,pow_one,hw.pow_eq_one_iff_dvd] at h
  exact (by decide : ¬18∣30) h

theorem disjoint_BC (hw : IsPrimitiveRoot w 30) (hu : IsPrimitiveRoot u 30) :
    B.number w ≠ C.number u := by
  intro he
  have h := entry B hw (equal_B hw) C hu (equal_C hu) he
  simp only [B,C,pow_one] at h
  rcases h with h|h|h|h|h|h
  · exact rule_out hw hu 4 15 (by decide) (by decide) h
  · exact rule_out hw hu 5 6 (by decide) (by decide) h
  · exact rule_out hw hu 2 15 (by decide) (by decide) h
  · exact rule_out hw hu 21 10 (by decide) (by decide) h
  · exact rule_out hw hu 3 10 (by decide) (by decide) h
  exact rule_out hw hu 8 15 (by decide) (by decide) h

theorem inject_C (hw : IsPrimitiveRoot w 30) (hu : IsPrimitiveRoot u 30)
    (he : C.number w = C.number u) : w=u := by
  have h := first_mem C hw (equal_C hw) C hu (equal_C hu) he
  have hw6 : (w^5)^6=1 := by rw [←pow_mul];exact hw.pow_eq_one
  have avoid (j : ℕ) (hj : ¬30∣j*6) : w^5≠u^j := by
    intro h
    rw [h,←pow_mul,hu.pow_eq_one_iff_dvd] at hw6
    exact hj hw6
  simp only [C,Table.pattern,edge,mem_insert,mem_singleton] at h
  have hx : w^5 ∈ ({w^4,w^5} : Finset ℂ) := by simp
  rcases h with h|h|h
  · have hy : w^4 ∈ ({w^4,w^5} : Finset ℂ) := mem_insert_self _ _
    rw [h,mem_insert,mem_singleton] at hx hy
    have h5 := hx.resolve_left (avoid 4 (by decide))
    have h4 := hy.resolve_right (fun e => (by decide : (4:ℕ)≠5)
      (hw.pow_inj (by decide) (by decide) (e.trans h5.symm)))
    apply mul_left_cancel₀ (pow_ne_zero 4 (hw.ne_zero (by decide)))
    rw [←pow_succ,h5,h4,←pow_succ]
  · rw [h,mem_insert,mem_singleton] at hx
    exact (hx.elim (avoid 2 (by decide)) (avoid 21 (by decide))).elim
  rw [h,mem_insert,mem_singleton] at hx
  exact (hx.elim (avoid 3 (by decide)) (avoid 8 (by decide))).elim

end Trio

end Cotangent
