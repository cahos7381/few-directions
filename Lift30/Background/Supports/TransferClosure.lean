module

public import Lift30.Background.Supports.TransferBasic

/-!
# Algebraic closure and cardinality of the complex ultrapower
-/

@[expose] public section

noncomputable section
open Filter Cardinal Polynomial
open scoped Classical
namespace Directions
namespace Transfer

def point (i : ℕ) : (ℕ → ℂ) →+* ℂ := Pi.evalRingHom (fun _ => ℂ) i

theorem point_eval (q : (ℕ → ℂ)[X]) (u : ℕ → ℂ) (i : ℕ) :
    Polynomial.eval (u i) (q.map (point i)) = (Polynomial.eval u q) i := by
  change Polynomial.eval (point i u) (q.map (point i)) = point i (Polynomial.eval u q)
  rw [eval_map,eval₂_at_apply]

theorem ofSeq_eval (q : (ℕ → ℂ)[X]) (u : ℕ → ℂ) :
    Polynomial.eval (ofSeq u) (q.map ofSeq) =
      ofSeq (fun i => Polynomial.eval (u i) (q.map (point i))) := by
  simp only [point_eval]
  rw [eval_map,eval₂_at_apply]

theorem degree_ne_zero {q : ℂ[X]} {k : ℕ} (hk : 0 < k) (h : q.coeff k = 1) :
    q.degree ≠ 0 := by
  intro he
  have hzero : q.natDegree = 0 := natDegree_eq_of_degree_eq_some he
  have := coeff_eq_zero_of_natDegree_lt (show q.natDegree < k by rwa [hzero])
  exact one_ne_zero (h.symm.trans this)

theorem lifted_root (q : (ℕ → ℂ)[X]) {k : ℕ} (hk : 0 < k)
    (h : ofSeq (q.coeff k) = 1) :
    ∃ x, Polynomial.eval x (q.map ofSeq) = 0 := by
  have h' : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), q.coeff k i = 1 :=
    ofSeq_eq.mp (h.trans ofSeq.map_one.symm)
  let u := fun i => Classical.epsilon (fun x => (q.map (point i)).IsRoot x)
  refine ⟨ofSeq u,?_⟩
  rw [ofSeq_eval,← ofSeq.map_zero,ofSeq_eq]
  refine h'.mono (fun i hi => ?_)
  have hp : (q.map (point i)).coeff k = 1 := by rw [coeff_map];exact hi
  exact Classical.epsilon_spec (IsAlgClosed.exists_root _ (degree_ne_zero hk hp))

instance : IsAlgClosed Ultra := by
  apply IsAlgClosed.of_exists_root
  intro p hp hirr
  obtain ⟨q,hq⟩ := Polynomial.map_surjective ofSeq ofSeq_surjective p
  have h : ofSeq (q.coeff p.natDegree) = 1 := by
    rw [← coeff_map,hq,hp.coeff_natDegree]
  exact hq ▸ lifted_root q hirr.natDegree_pos h

theorem cardinal : #Ultra = #ℂ := by
  refine le_antisymm ((Cardinal.mk_le_of_surjective ofSeq_surjective).trans ?_)
    (Cardinal.mk_le_of_injective embed.injective)
  simp only [mk_arrow,lift_id,mk_complex,mk_nat,continuum_power_aleph0,le_refl]

end Transfer
end Directions
