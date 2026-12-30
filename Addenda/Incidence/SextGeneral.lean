module

public import Addenda.Incidence.SextBase

/-!
# Verifying general position for every parameter in the open interval
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sext

open scoped Classical
variable {P Q : Finset ℂ} {x y z : ℂ} {t : ℝ}

theorem sq_general : General sq := by
  intro x hx y hy z hz hxy hxz hyz h
  have he := (collinear_iff_turn hxy hxz).mp h
  simp only [sq,mem_insert,mem_singleton] at hx hy hz
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
    rcases hz with rfl|rfl|rfl|rfl <;> try contradiction
  all_goals norm_num [turn,det] at he

theorem first (ht : 0<t) (hu : t<1) : General (insert (-(t:ℂ)) sq) := by
  apply extend sq_general
  intro x hx y hy hn he
  simp only [sq,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> try contradiction
  all_goals simp only [turn,det,sub_re,sub_im,ofReal_re,ofReal_im,neg_re,neg_im] at he
  all_goals linarith

theorem general (ht : 0<t) (hu : t<1) : General (family t) := by
  apply extend (first ht hu)
  intro x hx y hy hn he
  simp only [sq,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl <;> try contradiction
  all_goals simp only [turn,det,sub_re,sub_im,ofReal_re,ofReal_im,neg_re,neg_im] at he
  all_goals linarith

end Sext

end Directions
