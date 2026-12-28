module

public import Directions.Occupancy.SweepFamily
public import Directions.Occupancy.Chain
public import Directions.Occupancy.HullConcentrate

/-!
# Finite conic families with at most four shared sample points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sweep

open scoped Classical

variable {α : Type*} {E F : Finset α} {w : α → ℕ} {e f : α}
    {n k b i j t u m : ℕ}

open Corners

variable {O : Finset ℂ} {q : α → Coeff} {R M N I' : ℕ}

/-- The four-point condition only has to be checked on the sample. -/
structure Ordinary (E : Finset α) (O : Finset ℂ) (q : α → Coeff) : Prop where
  nz : ∀ e ∈ E, q e ≠ 0
  pair : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (locus O (q e) ∩ locus O (q f)).card ≤ 4

theorem transport (F : PlaneMap) (q : Coeff) :
    ∃ p : Coeff, (∀ z, eval (F z) p = eval z q) ∧ (q ≠ 0 → p ≠ 0) := by
  obtain ⟨a,b,c,d,e,f,h⟩ := quadValue_affine F.symm (q 0) (q 1) (q 2) (q 3) (q 4) (q 5)
  let p : Coeff := ![a,b,c,d,e,f]
  have he (z) : eval (F z) p = eval z q := by
    change quadValue a b c d e f (F z) = _
    rw [←h,F.symm_apply_apply]
    rfl
  refine ⟨p,he,fun hn hz => hn ?_⟩
  have hz' (z) : quadValue (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) z = 0 := by
    change eval z q = 0
    rw [←he,hz,map_zero]
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := quadValue_zero hz'
  funext i
  fin_cases i <;> simp [h₀,h₁,h₂,h₃,h₄,h₅]

namespace Ordinary

variable (a : Ordinary E O q)
include a

theorem separate :
    ∃ (F : PlaneMap) (p : α → Coeff), Set.InjOn re ↑(O.image F) ∧ Ordinary E (O.image F) p ∧
      ∀ e, (locus (O.image F) (p e)).card = (locus O (q e)).card := by
  obtain ⟨F,hF⟩ := shear_separates O
  choose p hp hu using fun e => transport F (q e)
  have h (e) : locus (O.image F) (p e) = (locus O (q e)).image F := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hz⟩ := mem_filter.mp hx
      obtain ⟨z,hz',rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz',by rwa [←hp]⟩,rfl⟩
    · intro hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨hz,hx⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_image_of_mem F hz,(hp e z).trans hx⟩
  refine ⟨F,p,hF,⟨fun e he => hu e (a.nz e he),?_⟩,
    fun e => by rw [h,card_image_of_injective _ F.injective]⟩
  intro e he f hf hne
  rw [h,h,←image_inter _ _ F.injective,card_image_of_injective _ F.injective]
  exact a.pair _ he _ hf hne

theorem single (he : e ∈ E) (hf : f ∈ E) (h : 5 ≤ (locus O (q e) ∩ locus O (q f)).card) :
    f = e := by
  by_contra hn
  exact (by decide : ¬ 5 ≤ 4) (h.trans (a.pair _ he _ hf (Ne.symm hn)))

end Ordinary


namespace Ordinary

variable (a : Ordinary E O q)
include a

theorem family (hs : Set.InjOn re ↑O) (hr : 2 ≤ R) :
    Family E O q (fun e => locus O (q e)) (fun _ => 1) (fun _ => 1) (fun _ => 1) (R^5) := by
  refine ⟨hs,a.nz,fun _ _ => locus_subset ..,fun _ _ _ hx => (mem_filter.mp hx).2,
    fun _ _ => by decide,fun _ _ => by decide,fun _ _ => by decide,fun _ _ => by simp,?_,?_⟩
  · intro e he X hx hc
    apply le_trans _ (card_singleton e).le
    apply card_le_card
    intro f hf
    obtain ⟨hf,hf'⟩ := mem_filter.mp hf
    exact mem_singleton.mpr (a.single he hf (hc.ge.trans (card_le_card (subset_inter hx hf'))))
  intro e he
  simp only [sum_const,smul_eq_mul,mul_one]
  apply le_trans _ (Nat.pow_le_pow_left hr 5)
  have ht : (E.filter fun f => 5 ≤ ((locus O (q e)).filter fun x => eval x (q f) = 0).card) ⊆
      {e} := by
    intro f hf
    obtain ⟨hf,hc⟩ := mem_filter.mp hf
    apply mem_singleton.mpr
    apply a.single he hf
    apply hc.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,hz⟩ := mem_filter.mp hp
    exact mem_inter.mpr ⟨hp,mem_filter.mpr ⟨locus_subset _ _ hp,hz⟩⟩
  have hh := card_le_card ht
  rw [card_singleton] at hh
  omega

theorem global (hs : Set.InjOn re ↑O) (hr : 0 < R) (hm : E.card ≤ R^5) :
    ∑ e ∈ E, (locus O (q e)).card ≤ 37*O.card*R^4 + 40*R^5 := by
  obtain ⟨s,_,hi,ht⟩ := schedule hs
  let U := range O.card
  let T := fun e => U.filter fun i => eval (s i) (q e) = 0
  have hz (e) : (T e).image s = locus O (q e) := by
    ext z
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨ht ▸ mem_image_of_mem s hi,hz⟩
    · intro h
      obtain ⟨h,hz⟩ := mem_filter.mp h
      rw [←ht] at h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hz⟩,rfl⟩
  have hf : Five E T (fun _ => 1) := by
    intro e he X hx hX
    apply le_trans _ (card_singleton e).le
    apply card_le_card
    intro f hf
    obtain ⟨hf,hf'⟩ := mem_filter.mp hf
    have hu := hi.mono (coe_subset.mpr (show X ⊆ U from hx.trans (filter_subset ..)))
    apply mem_singleton.mpr
    apply a.single he hf
    rw [←hX,←card_image_of_injOn hu,←hz,←hz]
    exact card_le_card (subset_inter (image_mono _ hx) (image_mono _ hf'))
  have h := hf.local_bound (R := R) (w := fun _ => 1) (d := fun _ => 1)
    (A := U) (fun _ _ => filter_subset ..) (fun _ _ => by decide) (fun _ _ => by decide)
    (fun _ _ => by decide) (fun _ _ => by simp) hr (by simp;omega)
  simp only [one_mul,U,card_range] at h
  exact (sum_le_sum fun e _ => by rw [←hz];exact card_image_le).trans h

end Ordinary

end Sweep

end Directions
