module

public import Lift30.Background.Supports.RootLatticesFour

/-!
# Doubling pairs the four coordinates into two disjoint pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell

open scoped Classical Pointwise
open Pressure Pressure.Cover Multiplicative
variable {L : AddSubgroup (Grid 4)} {K : Type*} [AddCommGroup K]
  {W : Type*} [AddCommGroup W] {i j k : Fin 4}
def twiceSign (b : Bool) (x : W) := if b then x+x else -(x+x)
def duet (w : Fin 4 → W) (i j : Fin 4) := ∃ b, w j=twiceSign b (w i)

theorem sign_switch {x : W} (h : 5 • x=0) (b : Bool) :
    x=twiceSign (!b) (twiceSign b x) := by
  have hh : x+x+(x+x)+x=0 := by
    simpa only [show 5=2+2+1 by decide,add_smul,one_smul,two_smul] using h
  cases b
  · simp only [twiceSign,Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
    rw [←neg_add,eq_neg_iff_add_eq_zero,add_comm]
    exact hh
  simp only [twiceSign,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
  rw [eq_neg_iff_add_eq_zero,add_comm]
  exact hh

theorem Tiling.flip (f : Tiling L) (h : duet (marks L) i j) :
    duet (marks L) j i := by
  obtain ⟨b,hb⟩ := h
  exact ⟨!b,by rw [hb];exact sign_switch (f.five i) b⟩

theorem Tiling.duet_unique (f : Tiling L) (h : duet (marks L) i j)
    (h' : duet (marks L) i k) : j=k := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  apply f.agree
  rw [ha,hb]
  cases a <;> cases b <;> simp [twiceSign]

theorem Tiling.mate (f : Tiling L) (i : Fin 4) :
    ∃ j, i≠j ∧ duet (marks L) i j := by
  have h := f.hollow
  obtain ⟨hi,hc⟩ := abelian_inj h.group h.index
  have ht := h.doubling hi hc (by rw [h.parameters.1]) (values_mem _ i)
  obtain ⟨⟨j,b⟩,-,he⟩ := mem_image.mp ht
  change ofAdd (if b then marks L j else -marks L j)=ofAdd (marks L i+marks L i) at he
  have hv := ofAdd.injective he
  refine ⟨j,?_,b,?_⟩
  · intro h'
    subst j
    cases b
    · have hh : (ofAdd (marks L i))^3=1 := by
        change -marks L i=marks L i+marks L i at hv
        rw [pow_succ,sq]
        change ofAdd (marks L i+marks L i+marks L i)=ofAdd 0
        rw [←hv,neg_add_cancel]
      exact h.missing (hh ▸ h.cube (values_mem _ i))
    change marks L i=marks L i+marks L i at hv
    exact mark_ne f (by decide) i (add_left_cancel (hv.symm.trans (add_zero _).symm))
  cases b
  · change -marks L j=marks L i+marks L i at hv
    change marks L j= -(marks L i+marks L i)
    rw [←hv,neg_neg]
  exact hv

end Shell

end Directions
