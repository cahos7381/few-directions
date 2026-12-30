module

public import Addenda.Incidence.TripleFamily

/-!
# Exactly three parameters for the first family and one for the second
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

variable {K : ℕ} {i j : Mark} {S T : Finset Mark}

namespace Grid

variable (g : Grid O A u h)
include g

theorem first_fibre {C : Cut} (ha : a ∈ seeds A (code u) first C) :
    (seeds A (code u) first C).filter (fun b => first (code u) b = first (code u) a) =
      triangle a := by
  obtain ⟨q,hp⟩ := g.one ha
  obtain ⟨ha,hf,hs⟩ := mem_seeds.mp ha
  ext b
  rw [mem_filter]
  constructor
  · rintro ⟨hb,he⟩
    have hh := (g.one hb).2
    rw [he] at hh
    have hm : spin (code u) b ∈ first (code u) a := by rw [←he];exact mem_insert_self ..
    have hx := q.unique (mem_insert_self ..) hm hp hh
    have h : b ∈ first (code u) a := by rw [←he];exact mem_insert_of_mem (mem_insert_self ..)
    have ht := mem_seeds.mp hb
    exact (mem_insert.mp h).resolve_left (by rw [hx];exact (spin_ne_self (C.clear ht.2.1) (g.nz ht.1) g.code_nz).symm)
  intro hb
  have het := first_rotate (p := code u) (g.nz ha) hb
  exact ⟨mem_seeds.mpr ⟨hs (mem_insert_of_mem hb),C.stable hf (tri_pow hb),
    by rwa [het]⟩,het⟩

theorem first_count (C : Cut := broad) :
    (seeds A (code u) first C).card = 3*(family A (code u) first C).card := by
  have hh (X) (hX : X ∈ family A (code u) first C) :
      ((seeds A (code u) first C).filter (fun a => first (code u) a = X)).card = 3 := by
    obtain ⟨a,ha,rfl⟩ := mem_family.mp hX
    rw [g.first_fibre ha,tri_size (g.nz (mem_seeds.mp ha).1)]
  unfold family at *
  rw [card_eq_sum_card_image (first (code u)),sum_congr rfl hh,sum_const,smul_eq_mul,mul_comm]

theorem second_count (C : Cut := broad) :
    (seeds A (code u) second C).card = (family A (code u) second C).card := by
  rw [family,card_image_of_injOn]
  intro a ha b hb he
  obtain ⟨q,hp⟩ := g.two ha
  have ht := (g.two hb).2
  rw [←he] at ht
  exact q.unique (mem_insert_self ..) (by rw [he];exact mem_insert_self ..) hp ht

theorem apart (C : Cut := broad) :
    Disjoint (family A (code u) first C) (family A (code u) second C) := by
  apply disjoint_left.mpr
  intro X hx hy
  obtain ⟨a,ha,rfl⟩ := mem_family.mp hx
  obtain ⟨x,hx,he⟩ := mem_family.mp hy
  obtain ⟨q,hp⟩ := g.one ha
  have ht := (g.two hx).2
  rw [he] at ht
  have hi := q.unique (mem_insert_self ..) (by rw [←he];exact mem_insert_self ..) hp ht
  obtain ⟨hx,hf,hs⟩ := mem_seeds.mp hx
  have hm : spin (code u) x ∈ first (code u) a := by
    rw [←he];exact mem_insert_of_mem (mem_insert_self ..)
  have hc := tri_pow ((mem_insert.mp hm).resolve_left (by
    rw [hi];exact spin_ne_self (C.clear hf) (g.nz hx) g.code_nz))
  rw [spin,div_pow,neg_pow,div_eq_iff (pow_ne_zero _ g.code_nz)] at hc
  rw [spin,div_eq_iff g.code_nz] at hi
  apply (C.clear hf).avoid (k := 4) (by decide)
  apply mul_left_cancel₀ (g.nz hx)
  linear_combination -hc + (code u)^3*hi

end Grid

end Triple

end Trace

end Directions
