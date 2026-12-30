module

public import Addenda.Incidence.Trine4Flower

/-!
# Algebra and support of the split-vertex terms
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
namespace Four

open Atoms Frequency Tangencies Generic Triple
variable {P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' l : ℂ} {J : ℤ} {E : ℂ → ℂ → ℤ} {Z : Finset ℂ} {C : ℂ → ℂ} {ρ : ℂ} {α β γ δ : ℂ}

theorem cube_unit : cube^conductor=1 :=
  (primitive.pow_eq_one_iff_dvd conductor).mpr (by decide)

theorem satellites_sum (α : ℂ) : cube*(-α)+cube^2*(-α)=α := by
  linear_combination -α*cube_sum

theorem satellites_prod (α : ℂ) : cube*(-α)*(cube^2*(-α))=α^2 := by
  linear_combination α^2*cube_pow

namespace Blossom
variable (O : Ordered h Y α β γ)
include O

theorem apart (hu : u ∈ Y) (hne : α ≠ u) :
    cube*(-α) ≠ u ∧ cube^2*(-α) ≠ u := by
  have hv : Even conductor := by decide
  constructor
  · intro he
    apply hne
    apply O.clean.inj O.pos O.sub hu O.first
    rw [←he,mul_pow,hv.neg_pow,cube_unit,one_mul]
  intro he
  apply hne
  apply O.clean.inj O.pos O.sub hu O.first
  rw [←he,mul_pow,hv.neg_pow,←pow_mul,mul_comm 2,pow_mul,cube_unit,one_pow,one_mul]

theorem four : (flower Y α).card=4 := by
  have hs : cube*(-α) ≠ cube^2*(-α) := fun e => cube_diff
    (mul_right_cancel₀ (neg_ne_zero.mpr (O.nz O.first)) e)
  obtain ⟨ha,hb⟩ := apart O O.second O.xy
  obtain ⟨hc,hd⟩ := apart O O.third O.xz
  rw [flower_eq O]
  simp only [card_insert_of_notMem (show cube*(-α) ∉ ({cube^2*(-α),β,γ}:Finset ℂ) by
    simpa only [mem_insert,mem_singleton,not_or] using And.intro hs (And.intro ha hc)),
    card_insert_of_notMem (show cube^2*(-α) ∉ ({β,γ}:Finset ℂ) by
      simpa only [mem_insert,mem_singleton,not_or] using And.intro hb hd),card_pair O.yz]

theorem basis (hd : 3 ∣ h) : flower Y α ⊆ roots h := by
  have ha := Moving.neg_root O.pos O.ev (O.sub O.first)
  have ht := cube_in O.pos hd
  have hs := mul_mem_roots O.pos ht ht
  rw [←sq] at hs
  rw [flower_eq O]
  exact insert_subset (mul_mem_roots O.pos ht ha) (insert_subset (mul_mem_roots O.pos hs ha)
    (insert_subset (O.sub O.second) (singleton_subset_iff.mpr (O.sub O.third))))

theorem sum_eq : ∑ x ∈ flower Y α, x = ∑ y ∈ Y, y := by
  have hs : cube*(-α) ≠ cube^2*(-α) := fun e => cube_diff
    (mul_right_cancel₀ (neg_ne_zero.mpr (O.nz O.first)) e)
  obtain ⟨ha,hb⟩ := apart O O.second O.xy
  obtain ⟨hc,hd⟩ := apart O O.third O.xz
  have he : ∑ y ∈ Y, y = α+(β+γ) := by rw [O.list];simp [O.xy,O.xz,O.yz]
  rw [he,flower_eq O]
  simp only [sum_insert (show cube*(-α) ∉ ({cube^2*(-α),β,γ}:Finset ℂ) by
    simpa only [mem_insert,mem_singleton,not_or] using And.intro hs (And.intro ha hc)),
    sum_insert (show cube^2*(-α) ∉ ({β,γ}:Finset ℂ) by
      simpa only [mem_insert,mem_singleton,not_or] using And.intro hb hd),
    sum_insert (show β ∉ ({γ}:Finset ℂ) by simpa using O.yz),sum_singleton]
  rw [←add_assoc,satellites_sum]

end Blossom


namespace Blossom
variable (O : Ordered h Y α β γ)
include O

theorem equation (hd : 3 ∣ h) :
    moment (flower Y α) (α*key Y) (productOf (flower Y α)) = 0 := by
  have hu : Phase.UnitSet (flower Y α) := fun _ h => roots_unit O.pos (basis O hd h)
  have he := O.reference.eq
  have hx := O.nz O.first
  have hy := O.nz O.second
  have hz := O.nz O.third
  rw [moment_four hu (four O) (flower_eq O)]
  have hp : productOf Y = α*β*γ := by
    rw [productOf,O.list]
    simp [O.xy,O.xz,O.yz,mul_assoc]
  have hq : ∑ a ∈ Y, a = α+β+γ := by rw [O.list];simp [O.xy,O.xz,O.yz,add_assoc]
  have hs : (∑ a ∈ Y, a⁻¹) = α⁻¹+β⁻¹+γ⁻¹ := by rw [O.list];simp [O.xy,O.xz,O.yz,add_assoc]
  rw [moment,hp,hq,hs] at he
  have hf : key Y*(α+β+γ)+(β*γ+α*γ+α*β)=0 := by rw [←he];field_simp
  rw [vertexSum]
  linear_combination α*hf + (β+γ)*satellites_prod α + (α*key Y+β*γ)*satellites_sum α

end Blossom

theorem linear_shape (Q : TripleSet h Y) (hx : X ∈ tests (roots h) (key Y))
    (g : Layout X Y E 1 C ρ) :
    3 ∣ h ∧ ∃ α ∈ Y, ∃ q ∈ roots h, q^2*α=1 ∧ X = rotate q (flower Y α) := by
  obtain ⟨α,β,γ,x,y,z,w,F⟩ := g.linear Q
  have O := F.o
  obtain ⟨q,hq,he⟩ := F.recover g
  have hs := (mem_tests.mp hx).1
  rw [he] at hs
  have hu (x) (hx : x ∈ flower Y α) : q*x ∈ roots h := hs
    (show q*x ∈ rotate q (flower Y α) from mem_image_of_mem _ hx)
  have hv := multiplier Q.pos (Q.sub O.second) (hu β (by rw [flower_eq O];simp))
  have hp := hu (cube*(-α)) (by rw [flower_eq O];simp)
  rw [mul_left_comm] at hp
  have hd := multiplier Q.pos (mul_mem_roots Q.pos hv (Moving.neg_root Q.pos Q.ev (Q.sub O.first))) hp
  have ht := (primitive.pow_eq_one_iff_dvd h).mp ((mem_roots Q.pos).mp hd)
  have hn := Blossom.sum_eq O
  exact ⟨ht,α,O.first,q,hv,fix_scale hx (unit_ne Q.unit) hq he (by rw [hn];exact Q.reference.ne)
    (Blossom.equation O ht),he⟩

end Four

end Trine

end Trace

end Directions
