module

public import Lift30.Background.Supports.TransferMotion

/-!
# Bounded sets invariant under all complex ultrapower identifications
-/

@[expose] public section

noncomputable section
open Filter Cardinal Polynomial
open scoped Classical
namespace Directions
namespace Transfer

def rationalHom {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (f : K →+* L) : K →ₐ[ℚ] L :=
  { f with commutes' := f.map_rat_algebraMap }

theorem eval_embedded (p : ℂ[X]) (u : ℕ → ℂ) :
    Polynomial.eval (ofSeq u) (p.map embed) =
      ofSeq (fun i => Polynomial.eval (u i) p) := by
  rw [embed,← Polynomial.map_map,ofSeq_eval]
  refine congrArg ofSeq (funext fun i => ?_)
  have h : (point i).comp (Pi.constRingHom ℕ ℂ) = RingHom.id ℂ := rfl
  rw [Polynomial.map_map,h,Polynomial.map_id]

theorem root_witness {u : ℕ → ℂ} (ha : IsAlgebraic ℚ (ofSeq u)) :
    ∃ p : ℂ[X], p ≠ 0 ∧ ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), p.IsRoot (u i) := by
  obtain ⟨p,hp,he⟩ := ha
  let q := p.map (algebraMap ℚ ℂ)
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hp
  refine ⟨q,hq,(ofSeq_eq (u:=fun i => Polynomial.eval (u i) q) (v:=0)).mp ?_⟩
  have h : q.map embed = p.map (algebraMap ℚ Ultra) := by
    rw [show q = p.map (algebraMap ℚ ℂ) from rfl,Polynomial.map_map,
      RingHom.ext_rat (embed.comp (algebraMap ℚ ℂ)) (algebraMap ℚ Ultra)]
  rw [←eval_embedded,h,eval_map,←aeval_def,he,ofSeq.map_zero]

theorem no_injection {u : ℕ → ℂ} (hu : Function.Injective u)
    (ha : IsAlgebraic ℚ (ofSeq u)) : False := by
  obtain ⟨p,hp,he⟩ := root_witness ha
  have hf : (u ⁻¹' {x | p.IsRoot x}).Finite := (finite_setOfPred_isRoot hp).preimage hu.injOn
  exact hf.notMem_hyperfilter he

variable {S : Set ℂ}

theorem sequence_algebraic (hb : ∃ B : ℝ, ∀ x∈S, ‖x‖ ≤ B)
    (hs : ∀ (e : Ultra ≃+* ℂ) (u : ℕ → ℂ), (∀ i, u i ∈ S) → eval e u ∈ S)
    (u : ℕ → ℂ) (hu : ∀ i, u i ∈ S) : IsAlgebraic ℚ (ofSeq u) := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨e⟩ := ultra_equiv
  have h := bounded_orbit (e (ofSeq u)) (B:=B) (fun σ => hB _ (hs (e.trans σ) u hu))
  have hh : IsAlgebraic ℚ (e.symm (e (ofSeq u))) :=
    h.algHom (rationalHom e.symm.toRingHom)
  rwa [e.symm_apply_apply] at hh

theorem finite (hb : ∃ B : ℝ, ∀ x∈S, ‖x‖ ≤ B)
    (hs : ∀ (e : Ultra ≃+* ℂ) (u : ℕ → ℂ), (∀ i, u i ∈ S) → eval e u ∈ S) :
    S.Finite ∧ ∀ x∈S, IsAlgebraic ℚ x := by
  constructor
  · by_contra h
    have hi : S.Infinite := h
    let f := hi.natEmbedding S
    have hu : Function.Injective (fun i => (f i : ℂ)) := Subtype.val_injective.comp f.injective
    exact no_injection hu (sequence_algebraic hb hs _ (fun i => (f i).property))
  intro x hx
  have ha := sequence_algebraic hb hs (fun _ => x) (fun _ => hx)
  obtain ⟨p,hp,he⟩ := ha
  refine ⟨p,hp,embed.injective ?_⟩
  rw [map_zero,aeval_def,eval₂_eq_eval_map,←eval₂_at_apply,eval₂_eq_eval_map,Polynomial.map_map,
    RingHom.ext_rat (embed.comp (algebraMap ℚ ℂ)) (algebraMap ℚ Ultra),eval_map,←aeval_def]
  exact he

end Transfer
end Directions
