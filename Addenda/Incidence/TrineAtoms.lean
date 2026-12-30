module

public import Addenda.Incidence.TrineScalar

/-!
# No proper vanishing subsum on the six marks of a free triple
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine

open Atoms Frequency Tangencies Generic
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' : ℂ}

theorem equilateral (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1)
    (he : x+y+z=0) : x^3=y^3 := by
  have ha := unit_conj hx
  have hb := unit_conj hy
  have hc := unit_conj hz
  have hv := congrArg (conj : ℂ → ℂ) he
  rw [map_add,map_add,map_zero] at hv
  have hs : x*y+x*z+y*z=0 := by
    linear_combination x*y*z*hv - y*z*ha - x*z*hb - x*y*hc
  linear_combination (x-y)*((x+y)*he-hs)

def star (Y : Finset ℂ) := Atoms.val (key Y) (productOf Y)

namespace TripleSet
variable (Q : TripleSet h Y)
include Q

theorem star_unit (ha : a ∈ marks Y) : ‖star Y a‖=1 :=
  val_norm Q.unit (roots_unit Q.pos (mon_mem Q.pos Q.sub Q.reference.base ha))

theorem side_inj (ha : a ∈ marks Y) (hc : c ∈ marks Y) (hs : a.2=c.2)
    (he : star Y a ^ conductor = star Y c ^ conductor) : a=c := by
  have hn := unit_ne Q.unit
  have hr := unit_ne (roots_unit Q.pos Q.reference.base)
  have hx := mem_marks.mp ha
  have hy := mem_marks.mp hc
  apply Prod.ext _ hs
  simp only [star,Atoms.val,mon,hs] at he
  cases g : c.2
  · simp only [g,Bool.false_eq_true,ite_false,one_mul,div_pow] at he
    rw [div_eq_mul_inv,div_eq_mul_inv] at he
    have ht := inv_injective (mul_left_cancel₀ (pow_ne_zero conductor hr) he)
    exact Q.clean.inj Q.pos Q.sub hy hx ht
  simp only [g,ite_true,mul_pow] at he
  exact Q.clean.inj Q.pos Q.sub hy hx (mul_left_cancel₀ (pow_ne_zero conductor hn) he)

theorem same_side (ha : a ∈ marks Y) (hc : c ∈ marks Y) (hs : a.2=c.2) (he : a ≠ c)
    (hd : d ∣ conductor) (hf : star Y a ^ d = star Y c ^ d) : False := by
  obtain ⟨k,hk⟩ := hd
  apply he
  apply Q.side_inj ha hc hs
  rw [hk,pow_mul,pow_mul,hf]

end TripleSet


namespace TripleSet
variable (Q : TripleSet h Y)
include Q

theorem opposite (ha : a ∈ marks Y) (hc : c ∈ marks Y) (he : a ≠ c)
    (hf : star Y a + star Y c = 0) : False := by
  by_cases hs : a.2=c.2
  · apply Q.same_side ha hc hs he (by decide : 2 ∣ conductor)
    rw [eq_neg_of_add_eq_zero_left hf,neg_sq]
  have h₁ := mon_mem Q.pos Q.sub Q.reference.base ha
  have h₂ := mon_mem Q.pos Q.sub Q.reference.base hc
  unfold star Atoms.val at hf
  cases h : a.2 <;> cases h' : c.2 <;> simp [h,h'] at hs hf
  · exact separate Q.pos Q.outside h₂ (Moving.neg_root Q.pos Q.ev h₁) (eq_neg_of_add_eq_zero_right hf)
  · exact separate Q.pos Q.outside h₁ (Moving.neg_root Q.pos Q.ev h₂) (eq_neg_of_add_eq_zero_left hf)

theorem short (hs : S ⊆ marks Y) (hp : 0 < S.card) (hl : S.card ≤ 3) :
    ∑ i ∈ S, star Y i ≠ 0 := by
  rcases (show S.card=1 ∨ S.card=2 ∨ S.card=3 by omega) with h₁|h₂|hcard
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h₁
    rw [sum_singleton]
    exact unit_ne (Q.star_unit (hs (mem_singleton_self _)))
  · obtain ⟨a,c,he,rfl⟩ := card_eq_two.mp h₂
    rw [sum_insert (by simpa using he),sum_singleton]
    exact Q.opposite (hs (by simp)) (hs (by simp)) he
  obtain ⟨a,c,i,h₁,h₂,h₃,rfl⟩ := card_eq_three.mp hcard
  have ha := hs (show a ∈ ({a,c,i} : Finset Mark) by simp)
  have hc := hs (show c ∈ ({a,c,i} : Finset Mark) by simp)
  have hi := hs (show i ∈ ({a,c,i} : Finset Mark) by simp)
  intro he
  simp [h₁,h₂,h₃,←add_assoc] at he
  have hs : a.2=c.2 ∨ a.2=i.2 ∨ c.2=i.2 := by
    cases a.2 <;> cases c.2 <;> cases i.2 <;> simp
  have hd : 3 ∣ conductor := by decide
  have ha' := Q.star_unit ha
  have hc' := Q.star_unit hc
  have hi' := Q.star_unit hi
  rcases hs with h|h|h
  · exact Q.same_side ha hc h h₁ hd (equilateral ha' hc' hi' he)
  · exact Q.same_side ha hi h h₂ hd (equilateral ha' hi' hc' (by linear_combination he))
  exact Q.same_side hc hi h h₃ hd (equilateral hc' hi' ha' (by linear_combination he))

theorem tile : Tile h (key Y) Y (productOf Y) (fun _ => 1) := by
  have sz := Q.clean.size
  have hf : ∑ a ∈ marks Y, star Y a = 0 := (Atoms.total _ _ _).trans Q.reference.eq
  refine ⟨Q.sub,Q.reference.base,card_pos.mp (by omega),by simp,by simp [sz],by simpa [bill,star] using hf,?_⟩
  intro S hs hn ht
  have ho : ∑ i ∈ S, star Y i ≠ 0 := by
    by_cases hl : S.card ≤ 3
    · exact Q.short hs hn hl
    intro he
    have hv := sum_sdiff (f:=star Y) hs
    rw [he,hf,add_zero] at hv
    have hc := card_sdiff_of_subset hs
    rw [mark_size,sz] at hc ht
    exact Q.short sdiff_subset (by omega) (by omega) hv
  simpa [bill,star] using ho

end TripleSet

end Trine

end Trace

end Directions
