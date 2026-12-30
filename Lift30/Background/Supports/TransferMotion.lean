module

public import Lift30.Background.Supports.TransferClosure
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# A transcendental complex number has an unbounded orbit
-/

@[expose] public section

noncomputable section
open Filter Cardinal Polynomial
open scoped Classical
namespace Directions
namespace Transfer

theorem complex_large : ℵ₀ < #ℂ := mk_complex ▸ aleph0_lt_continuum

theorem ultra_equiv : Nonempty (Ultra ≃+* ℂ) :=
  IsAlgClosed.ringEquiv_of_equiv_of_charZero (cardinal.symm ▸ complex_large)
    (Cardinal.eq.mp cardinal)

theorem move_basis {ι κ : Type} {v : ι → ℂ} {w : κ → ℂ}
    (hv : IsTranscendenceBasis ℚ v) (hw : IsTranscendenceBasis ℚ w)
    (e : ι ≃ κ) (i : ι) :
    ∃ σ : ℂ ≃+* ℂ, σ (v i) = w (e i) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let φ := (hv.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv ℚ e)).trans hw.1.aevalEquiv
  let a := hv.1.aevalEquiv (MvPolynomial.X i)
  have ha : algebraMap (Algebra.adjoin ℚ (Set.range v)) ℂ a = v i := by
    change (hv.1.aevalEquiv (MvPolynomial.X i) : ℂ) = _
    rw [hv.1.aevalEquiv_apply_coe,MvPolynomial.aeval_X]
  have hb : φ a = hw.1.aevalEquiv (MvPolynomial.X (e i)) := by
    simp only [φ,a,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply,
      MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X]
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ φ.toRingEquiv,?_⟩
  rw [←ha,IsAlgClosure.equivOfEquiv_algebraMap]
  change (φ a : ℂ) = _
  rw [hb,hw.1.aevalEquiv_apply_coe,MvPolynomial.aeval_X]

theorem basis_through {x : ℂ} (hx : Transcendental ℚ x) :
    ∃ S : Set ℂ, x ∈ S ∧ IsTranscendenceBasis ℚ (Subtype.val : S → ℂ) := by
  have hi : AlgebraicIndepOn ℚ id ({x} : Set ℂ) := by
    rw [AlgebraicIndepOn,algebraicIndependent_singleton_iff ⟨x,rfl⟩]
    exact hx
  obtain ⟨S,hS,hs⟩ := exists_isTranscendenceBasis_superset hi
  exact ⟨S,Set.singleton_subset_iff.mp hS,hs⟩

theorem move {x y : ℂ} (hx : Transcendental ℚ x) (hy : Transcendental ℚ y) :
    ∃ σ : ℂ ≃+* ℂ, σ x = y := by
  obtain ⟨S,hx,hS⟩ := basis_through hx
  obtain ⟨T,hy,hT⟩ := basis_through hy
  have h₁ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
    hS mk_le_aleph0 complex_large
  have h₂ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
    hT mk_le_aleph0 complex_large
  obtain ⟨e⟩ := Cardinal.eq.mp (h₁.symm.trans h₂)
  let i : S := ⟨x,hx⟩
  let j : T := ⟨y,hy⟩
  obtain ⟨σ,hσ⟩ := move_basis hS hT (e.trans (Equiv.swap (e i) j)) i
  rw [Equiv.trans_apply,Equiv.swap_apply_left] at hσ
  exact ⟨σ,hσ⟩

theorem bounded_orbit (x : ℂ) {B : ℝ} (hb : ∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ B) :
    IsAlgebraic ℚ x := by
  by_contra hx
  obtain ⟨n,hn⟩ := exists_nat_gt (B+‖x‖)
  have hy : Transcendental ℚ (x+n) := by
    intro h
    apply hx
    simpa using h.sub (isAlgebraic_natCast (R:=ℚ) (A:=ℂ) n)
  obtain ⟨σ,hσ⟩ := move hx hy
  have h := norm_sub_le (x+n) x
  rw [add_sub_cancel_left,Complex.norm_natCast,←hσ] at h
  exact hn.not_ge (h.trans (add_le_add_left (hb σ) _))

end Transfer
end Directions
