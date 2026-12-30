module

public import Lift30.Background.Groups.BeadLabel

/-!
# Labelled configurations grouped by oriented ratio
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Neck

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
def marked (l : ℕ) (δ : ℂ) := (roots l).biUnion fun a => withPair (2*l) a (a*δ)

theorem marked_form (h : S∈marked l δ) : affineClass S∈forms (2*l) δ := by
  obtain ⟨a,ha,hs⟩ := mem_biUnion.mp h
  obtain ⟨e,he⟩ := with_mem.mp hs
  have hp := e.pos
  obtain ⟨x,hx,rfl⟩ := square_root (by omega) ha
  have hn := unit_ne (roots_unit hp hx)
  have hv : x*x∈absent S (2*l) := by simp [he,sq]
  have hw : x^2*δ∈absent S (2*l) := by simp [he]
  have hf := e.scale (e.fixed hv hx rfl) hv hw (by rw [←sq];exact with_ne hs)
  rw [←sq,mul_div_cancel_left₀ _ (pow_ne_zero 2 hn)] at hf
  refine mem_image.mpr ⟨_,mem_family.mpr ⟨cut_border e.large hf,cut_gaps e.large hf⟩,?_⟩
  rw [shift_rotate (inv_ne_zero hn),affineClass_image]

theorem marked_size (hl : 0<l) (hd : d∈oddOrders l) (ht : δ∈tops d) :
    (marked l δ).card=l*2^(l/d-1) := by
  have hg := IsPrimitiveRoot.iff_orderOf.mpr (mem_filter.mp ht).2
  rw [marked,card_biUnion]
  · exact (sum_const_nat (fun a ha => label_pair hl ha hd hg)).trans (by rw [card_roots hl])
  intro a ha b hb hne
  refine disjoint_left.mpr ?_
  intro S h₁ h₂
  have he := (with_mem.mp h₁).2.symm.trans (with_mem.mp h₂).2
  rcases split_pair (with_ne h₁) he with ⟨h,-⟩|⟨h,i⟩
  · exact hne h
  have hn := unit_ne (roots_unit hl ha)
  have hv : δ^2=1 := mul_left_cancel₀ hn (by rw [sq,←mul_assoc,i,mul_one];exact h.symm)
  obtain ⟨-, -,hd',ho⟩ := odd_mem.mp hd
  exact ratio_ne hd' ho hg (inv_eq_of_mul_eq_one_right (by rwa [←sq])).symm

def band (l d : ℕ) := (tops d).biUnion (marked l)

theorem band_size (hl : 4≤l) (hd : d∈oddOrders l) :
    (band l d).card=d.totient/2*(l*2^(l/d-1)) := by
  obtain ⟨-, -,h,ho⟩ := odd_mem.mp hd
  have hs : (tops d).card=d.totient/2 := EvenRim.order_count ho dvd_rfl (by omega)
  rw [band,card_biUnion,←hs]
  · exact sum_const_nat fun _ ht => marked_size (by omega) hd ht
  intro δ hδ β hβ hn
  exact disjoint_left.mpr fun _ ha hb =>
    disjoint_left.mp (forms_disjoint hl hd hδ hβ hn) (marked_form ha) (marked_form hb)

end Turn.Neck

end Directions
