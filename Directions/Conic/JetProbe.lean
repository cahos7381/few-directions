module

public import Directions.Conic.JetStep

/-!
# Interpolation on every auxiliary line by divided differences
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

variable {W : ℂ → ℝ[X]} {J L : ℝ[X]}

theorem comp_bound (hd : F.natDegree≤k) (hj : J.natDegree≤1) :
    (F.comp J).natDegree≤k :=
  natDegree_comp_le.trans ((Nat.mul_le_mul hd hj).trans (Nat.mul_one k).le)

/-- For an affine test line (J,L), the interpolant has the prescribed value
at each of its intersections with the lines of the arrangement. -/
theorem probe (hp : Regular P) (hw : coherent P W) (hd : ∀ y∈P,(W y).natDegree≤k)
    (hj : J.natDegree≤1) (hl : L.natDegree≤1) :
    ∃ B : ℝ[X], B.natDegree≤k ∧ ∀ x∈P,∀ u:ℝ,
      (track x).eval (J.eval u)=L.eval u → B.eval u=(W x).eval (J.eval u) := by
  induction k generalizing P W with
  | zero =>
    rcases P.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · exact ⟨0,by simp⟩
    refine ⟨(W x).comp J,comp_bound (hd _ hx) hj,?_⟩
    intro y hy u _
    rw [eval_comp,constant hx hy hw hd]
  | succ k ih =>
    rcases P.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · exact ⟨0,by simp⟩
    obtain ⟨S,hs,hS,he⟩ := step hp hx hw hd
    obtain ⟨A,ha,h⟩ := ih (subset_regular hp (erase_subset ..)) hs hS
    refine ⟨(W x).comp J+(L-(track x).comp J)*A,?_,?_⟩
    · refine natDegree_add_le .. |>.trans (max_le (comp_bound (hd _ hx) hj) ?_)
      have hb := (natDegree_sub_le L ((track x).comp J)).trans
        (max_le hl (comp_bound (track_deg _) hj))
      exact natDegree_mul_le.trans (by omega)
    intro y hy u ht
    rw [eval_add,eval_mul,eval_sub,eval_comp,eval_comp,←ht]
    rcases eq_or_ne y x with rfl|hne
    · ring
    have hy' := mem_erase.mpr ⟨hne,hy⟩
    rw [h _ hy' _ ht]
    have hi := congrArg (Polynomial.eval (J.eval u)) (he _ hy')
    rw [eval_sub,eval_mul,eval_sub] at hi
    linarith

theorem envelope (hp : Regular P) (hj : J.natDegree≤1) (hl : L.natDegree≤1) :
    ∃ B : ℝ[X], B.natDegree≤2*deficit P ∧ ∀ x∈P,∀ u:ℝ,
      (track x).eval (J.eval u)=L.eval u → B.eval u=(weight P x).eval (J.eval u)^2 := by
  obtain ⟨B,hb,h⟩ := probe (k:=2*deficit P) hp (squares hp)
    (fun _ hx => by rw [natDegree_pow,weight_degree hp hx]) hj hl
  exact ⟨B,hb,fun x hx u ht => (h x hx u ht).trans (eval_pow ..)⟩

end Jet

end Directions
