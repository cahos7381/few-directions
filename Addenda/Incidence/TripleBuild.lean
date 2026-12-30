module

public import Addenda.Incidence.TripleSeparate

/-!
# The two parametrizations really give nonsplit quadrangles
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

variable {K : ℕ} {i j : Mark} {S T : Finset Mark} {f g : ℂ}

theorem four_prod (hu : Phase.UnitSet X) (hc : X.card = 4) (he : X = {a,b,c,d}) :
    productOf X = a*b*c*d := by
  obtain ⟨_,_,_,_,hab,hac,had,hbc,hbd,hcd⟩ := units_four hu hc he
  simp [productOf,he,hab,hac,had,hbc,hbd,hcd,mul_assoc]

theorem accept (q : Pair O A u (-u)) (ha : 5 ≤ A.card) (hs : X ⊆ A) (hc : X.card = 4)
    (he : X = {x,a,b,c}) (hv : vertexSum x a b c (code u) = 0)
    (hp : code u*x^2 = -(x*a*b*c)) (hn : -x ∉ X) :
    X ∈ remainder A u ∧ pivot X (code u) x := by
  have hu : Phase.UnitSet X := fun _ hx => q.unit _ (hs hx)
  have hx : x ∈ X := by rw [he];simp
  obtain ⟨hz,_,_,_,hd,_,_,_,_,hf⟩ := units_four hu hc he
  have ht : code u*x^2 = -productOf X := by rwa [four_prod hu hc he]
  refine ⟨mem_rem.mpr ⟨hs,hc,(q.vertex_sum ha hs hc he hd hf).mpr hv,?_⟩,(pivot_eq hz).mpr ht⟩
  rintro (h|h)
  · exact hn (h _ hx)
  have hh := (paired_at q.zero (mem_paired.mpr ⟨hs,hc,h⟩) hx).2
  obtain ⟨z,w,y,v,hX,h₁,h₂⟩ := h
  rw [four_prod hu hc hX,h₁,mul_assoc,h₂] at ht
  apply hh.symm
  rw [mate_eq hz]
  have h₃ : code u ≠ 0 := unit_ne (code_norm (fun e => q.diff (by simp [e])))
  apply mul_left_cancel₀ h₃
  linear_combination ht

theorem sat_sum (a : ℂ) : cube*a + cube^2*a = -a := by
  linear_combination a*cube_sum

theorem sat_prod (a : ℂ) : cube*a*(cube^2*a) = a^2 := by
  linear_combination a^2*cube_pow

theorem equation_one (hp : p ≠ 0) (h₁ : b+c = -a) (h₂ : b*c = a^2) :
    vertexSum (spin p a) a b c p = 0 ∧ p*(spin p a)^2 = -(spin p a*a*b*c) := by
  have ht : p*spin p a = -a^3 := by rw [spin,mul_div_cancel₀ _ hp]
  constructor
  · unfold vertexSum
    linear_combination ht + (p+spin p a*a)*h₁ + (spin p a+a)*h₂
  linear_combination spin p a*ht + spin p a*a*h₂

theorem equation_two (hp : p ≠ 0) (hx : x ≠ 0) (h₁ : b+c = -(p/x)) (h₂ : b*c = (p/x)^2) :
    vertexSum x (spin p x) b c p = 0 ∧ p*x^2 = -(x*spin p x*b*c) := by
  constructor
  · unfold vertexSum
    suffices he : p*(x+spin p x-p/x)-x*spin p x*(p/x)+(x+spin p x)*(p/x)^2 = 0 by
      linear_combination he + (p+x*spin p x)*h₁ + (x+spin p x)*h₂
    unfold spin
    field_simp
    ring
  rw [mul_assoc _ b c,h₂,spin]
  field_simp


theorem make_first (q : Pair O A u (-u)) (hl : 5 ≤ A.card) (ha : a ∈ A) (hf : free a (code u))
    (hs : first (code u) a ⊆ A) : first (code u) a ∈ remainder A u ∧
      pivot (first (code u) a) (code u) (spin (code u) a) := by
  have hn := unit_ne (q.unit _ ha)
  have hp : code u ≠ 0 := unit_ne (code_norm (fun e => q.diff (by simp [e])))
  have h := equation_one hp (sat_sum a) (sat_prod a)
  exact accept q hl hs (hf.first_size hn hp) rfl h.1 h.2 (hf.first_neg hn hp)

theorem make_second (q : Pair O A u (-u)) (hl : 5 ≤ A.card) (hx : x ∈ A) (hf : free x (code u))
    (hs : second (code u) x ⊆ A) : second (code u) x ∈ remainder A u ∧
      pivot (second (code u) x) (code u) x := by
  have hn := unit_ne (q.unit _ hx)
  have hp : code u ≠ 0 := unit_ne (code_norm (fun e => q.diff (by simp [e])))
  have h := equation_two hp hn (sat_sum (code u/x)) (sat_prod (code u/x))
  exact accept q hl hs (hf.second_size hn hp) rfl h.1 h.2 (hf.second_neg hn hp)

end Triple

end Trace

end Directions
