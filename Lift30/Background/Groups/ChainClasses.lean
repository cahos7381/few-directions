module

public import Lift30.Background.Groups.ChainHost

/-!
# Cardinality of the full moduli space for every finite case
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Brace

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
open Symmetry
open Moduli

def finiteCount (n m : ℕ) :=
  if n≤m ∧ m+4≤2*n then
    braceletCount m n+(if m+4=2*n then borderCount (n-1) else 0)
  else 0

theorem class_range (hn : 5≤n) (hs : (Moduli.classes n m).Nonempty) :
    n≤m ∧ m≤n.choose 2 := by
  obtain ⟨_,P,hc,he,hm,-⟩ := hs
  obtain ⟨F,-,-,-,hi⟩ := Wiring.Local.shear_zero P
  have hl := n_lower (P:=P.image F) ⟨he.general.image_affine F,hi⟩
    (by rw [card_image_of_injective _ F.injective];omega)
  rw [card_image_of_injective _ F.injective,card_lines,card_codes_affine,←card_lines] at hl
  exact ⟨by omega,by rw [←hc,←hm];exact lines_le_choose P⟩

theorem catalogue_count (hn : 5≤n) (hm : n≤m) (hl : m+4≤2*n) :
    (host n m m ∪ host n m (m+2)).card=finiteCount n m := by
  have hp : 0<m := by omega
  rw [card_union_of_disjoint (disjoint_host hn hp hl),full_host hp (by omega),
    bracelet_formula hn (by omega),finiteCount,ite_eq_left ⟨hm,hl⟩]
  congr 1
  split
  · rename_i he
    rw [show m=2*n-4 by omega,show 2*n-4+2=2*n-2 by omega]
    exact border_total hn
  rw [no_host (by omega) (by omega) (by omega),card_empty]

theorem count_finite (hn : 5≤n) (hf : (Moduli.classes n m).Finite) :
    (Moduli.classes n m).ncard=finiteCount n m := by
  by_cases hr : n≤m ∧ m+4≤2*n
  · rw [jamison_ellipse_catalogue hn (by omega) hf,Set.ncard_coe_finset]
    exact catalogue_count hn hr.1 hr.2
  have he : Moduli.classes n m=∅ := by
    by_contra h
    have := class_range hn (Set.ne_empty_iff_nonempty.mp h)
    rcases (Moduli.finite_iff hn).mp hf with ⟨h,-⟩|⟨h,-⟩|h <;> omega
  rw [he,Set.ncard_empty,finiteCount,ite_eq_right hr]

open Cardinal

theorem cardinality (hn : 5≤n) :
    Cardinal.mk (Moduli.classes n m)=
      if Moduli.Rigid n m then (finiteCount n m : Cardinal) else 𝔠 := by
  split
  · rename_i h
    have hf := h.finite hn
    let _ := hf.fintype
    rw [Cardinal.mk_fintype,←count_finite hn hf,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  rename_i h
  exact (jamison_ellipse_continuum hn (fun hf => h ((Moduli.finite_iff hn).mp hf))).2

end Turn.Brace

end Directions
