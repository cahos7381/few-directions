module

public import Addenda.Incidence.TrineSeed

/-!
# Six distinct contributions to a new direction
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

open Triple

namespace Ordered
variable (F : Ordered h Y x y z)
include F

theorem equation :
    moment (seed x y z) (-productOf Y*key Y) (productOf (seed x y z)) = 0 := by
  have hu : Phase.UnitSet (seed x y z) := fun _ h => roots_unit F.pos (F.basis h)
  have he := F.reference.eq
  have hx := F.nz F.first
  have hy := F.nz F.second
  have hz := F.nz F.third
  rw [moment_four hu F.four (show seed x y z = {x*y,y*y,-(x*z),-(z*z)} from rfl)]
  have hp : productOf Y = x*y*z := by
    rw [productOf,F.list]
    simp [F.xy,F.xz,F.yz,mul_assoc]
  have hq : ∑ a ∈ Y, a = x+y+z := by rw [F.list];simp [F.xy,F.xz,F.yz,add_assoc]
  have hs : (∑ a ∈ Y, a⁻¹) = x⁻¹+y⁻¹+z⁻¹ := by rw [F.list];simp [F.xy,F.xz,F.yz,add_assoc]
  rw [moment,hp,hq,hs] at he
  have hf : key Y*(x+y+z)+(y*z+x*z+x*y)=0 := by
    rw [←he]
    field_simp

  rw [hp,vertexSum]
  linear_combination -(x*y*z)*(y-z)*hf

theorem fits (hm : w ∈ roots h) (hw : w^2 = -productOf Y) :
    seed x y z ∈ tests (roots h) (w^2*key Y) := by
  refine mem_tests.mpr ⟨F.basis,F.four,by rw [hw];exact F.equation,?_⟩
  rintro (hs|⟨a,b,c,d,hX,hab,_⟩)
  · exact F.yz (F.dual F.second (hs _ (by simp [seed])))
  have ha := F.basis (show a ∈ seed x y z by rw [hX];simp)
  have hb := F.basis (show b ∈ seed x y z by rw [hX];simp)
  have hc := Moving.neg_root F.pos F.ev (mul_mem_roots F.pos ha hb)
  rw [hab,neg_neg] at hc
  have hd := inv_mem_roots F.pos (mul_mem_roots F.pos hm hm)
  apply F.outside
  convert mul_mem_roots F.pos hd hc using 1
  rw [←sq,inv_mul_cancel_left₀ (pow_ne_zero 2 (unit_ne (roots_unit F.pos hm)))]

end Ordered


namespace TripleSet
variable (Q : TripleSet h Y)
include Q

theorem ordered (hx : (y,z) ∈ Y.offDiag) : ∃ x, Ordered h Y x y z := by
  obtain ⟨hy,hz,he⟩ := mem_offDiag.mp hx
  have ha : ¬ Y ⊆ ({y,z} : Finset ℂ) := by
    intro ha
    have ht := (card_le_card ha).trans card_le_two
    rw [Q.clean.size] at ht
    omega
  obtain ⟨x,hx,hg⟩ := not_subset.mp ha
  simp only [mem_insert,mem_singleton,not_or] at hg
  exact ⟨x,Q,hx,hy,hz,hg.1,hg.2,he⟩

theorem six (hm : w ∈ roots h) (hw : w^2 = -productOf Y) :
    6 ≤ (tests (roots h) (key Y)).card := by
  have hn := unit_ne (roots_unit Q.pos hm)
  have hr : rotate w (roots h) = roots h := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun _ hu => mul_mem_roots Q.pos hm hu) (by rw [rot_n hn])
  have ho (s : ℂ × ℂ) (hs : s ∈ Y.offDiag) : ∃ x, Ordered h Y x s.1 s.2 :=
    Q.ordered hs
  choose! a ha using ho
  have hb : Y.offDiag.card = 6 := by rw [offDiag_card,Q.clean.size]
  rw [←rot_count hn,hr,←hb]
  apply card_le_card_of_injOn (fun s => seed (a s) s.1 s.2) (fun s hs => (ha s hs).fits hm hw)
  intro u hu v hv he
  dsimp only at he
  apply Prod.ext
  · apply (ha v hv).tag (ha u hu).second
    rw [←he]
    simp [seed]
  apply (ha v hv).dual (ha u hu).third
  rw [←he]
  simp [seed]

end TripleSet

end Trine

end Trace

end Directions
