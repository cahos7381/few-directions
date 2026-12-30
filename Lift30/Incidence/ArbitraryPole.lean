/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryEstimate
public import Lift30.Incidence.CapConic

/-!
# How exceptional points and occupied vertices compete for one axis
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open LinearBound Chord

namespace Wheel

open scoped ComplexConjugate

variable {P A : Finset ℂ} {h B : ℕ} {p x : ℂ}

structure Shape (P A : Finset ℂ) (h : ℕ) (p : ℂ) : Prop where
  main : Principal P A (fun z => ‖z‖ = 1) 2
  pos : 0 < h
  regular : OneLayer A h
  pole : p ∈ (P \ A).erase 0
  even : A.card+2 ≤ P.card → Even h

namespace Shape
variable (v : Shape P A h p)
include v

theorem nz : p ≠ 0 := (mem_erase.mp v.pole).1

theorem exc : p ∈ P \ A := (mem_erase.mp v.pole).2

theorem mem : p ∈ P := (mem_sdiff.mp v.exc).1

theorem off : ‖p‖ ≠ 1 := v.main.offCurve _ v.exc

theorem on_axis (hx : x ∈ P \ A) (hn : x ≠ 0) : code x = code p := by
  have ht := v.main.count
  have he : symmetry x = symmetry p := card_le_one.mp (show
      (((P \ A).erase 0).image symmetry).card ≤ 1 by omega)
    _ (mem_image_of_mem _ (mem_erase.mpr ⟨hn,hx⟩)) _ (mem_image_of_mem _ v.pole)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · rw [h]
  rw [h,code_neg]

theorem line (hx : x ∈ P \ A) : x = code p * conj x := by
  by_cases hn : x = 0
  · simp [hn]
  rw [←v.on_axis hx hn,code,div_mul_cancel₀ _ (by simpa using hn : conj x ≠ 0)]

theorem axis_mem (hc : A.card+2 ≤ P.card) : code p ∈ codes P := by
  have he := card_sdiff_add_card_eq_card v.main.sub
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (P \ A).card by omega)
  exact mem_codes.mpr ⟨x,(mem_sdiff.mp hx).1,y,(mem_sdiff.mp hy).1,hxy,
    axis_code (v.line hx) (v.line hy) hxy⟩

/-- At most B points of the set can lie on the axis. Its two possible
regular vertices, when missing, count towards the number of holes. -/
theorem axis_holes (hb : LineBound P B) (he : Even h)
    (hx : x ∈ roots h) (hx' : x^2 = code p) : P.card + 2 ≤ B + h := by
  let T : Finset ℂ := {x,-x}
  have ht : T ⊆ roots h := insert_subset hx
    (singleton_subset_iff.mpr (Moving.neg_root v.pos he hx))
  have hne : x ≠ -x := fun e => unit_ne (roots_unit v.pos hx) (neg_eq_self.mp e.symm)
  have hs : T.card = 2 := by simp [T,hne]
  have hd : Disjoint (P \ A) (A ∩ T) :=
    disjoint_left.mpr fun _ hz hz' => (mem_sdiff.mp hz).2 (mem_inter.mp hz').1
  have hl : ((P \ A) ∪ (A ∩ T)).card ≤ B := by
    refine hb.by_code (p:=0) (d:=code p)
      (union_subset sdiff_subset (inter_subset_left.trans v.main.sub)) ?_
    intro y hy hn
    rw [sub_zero]
    rcases mem_union.mp hy with hy|hy
    · exact v.on_axis hy hn
    have hm := (mem_inter.mp hy).2
    simp only [T,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl <;> simp [code_unit (roots_unit v.pos hx),hx']
  rw [card_union_of_disjoint hd] at hl
  have hu := card_le_card (union_subset v.regular.sub ht)
  rw [card_roots v.pos] at hu
  have := card_union_add_card_inter A T
  have := card_sdiff_add_card_eq_card v.main.sub
  omega

theorem target_seen : (targets P A p).image (fan p) ⊆ codes P := by
  apply image_subset_iff.mpr
  intro x hx
  unfold targets at hx
  split at hx
  · rename_i hn
    have he := Trim.mem_both.mp hx
    have hu : ‖x‖ = 1 :=
      he.elim (v.main.onCurve x) (fun h => by rw [←norm_neg];exact v.main.onCurve _ h)
    exact Hidden.cover_fan v.mem hn v.off hu (he.imp (v.main.sub ·) (v.main.sub ·))
  exact code_sub_mem (v.main.sub hx) v.mem (fun h => v.off (h ▸ v.main.onCurve x hx))

omit v in
theorem cover (P A : Finset ℂ) (p : ℂ) : A ⊆ targets P A p := by
  unfold targets
  split
  · exact subset_union_left
  exact Subset.refl _

theorem target_sub (he : Even h) : targets P A p ⊆ roots h := by
  unfold targets
  split
  · exact Trim.double v.pos he v.regular.sub
  exact v.regular.sub

theorem target_even (hf : A.card+3 ≤ P.card) : Even (targets P A p).card := by
  have hn := (v.main.full (by omega)).2.1 _ v.exc
  rw [targets,ite_eq_left (mem_sdiff.mp hn).1]
  have hu : ∀ x ∈ Trim.both A, x ≠ 0 := by
    intro x hx
    rcases Trim.mem_both.mp hx with h|h
    · exact unit_ne (v.main.onCurve _ h)
    exact neg_ne_zero.mp (unit_ne (v.main.onCurve _ h))
  have hh : (Trim.both A).image (-·) = Trim.both A := by
    ext x
    change x ∈ Trim.negs (Trim.both A) ↔ _
    rw [Trim.mem_negs,Trim.symmetric]
  have hp : (∏ x ∈ Trim.both A, -x) = ∏ x ∈ Trim.both A, x := by
    conv_rhs => rw [←hh]
    exact (prod_image (f:=fun x : ℂ => x) neg_injective.injOn).symm
  have heq : (fun x : ℂ => -x) = (fun x => -1*x) := funext fun x => (neg_one_mul x).symm
  rw [heq,prod_mul_distrib,prod_const] at hp
  by_contra ho
  rw [(Nat.not_even_iff_odd.mp ho).neg_one_pow,neg_one_mul,neg_eq_self] at hp
  exact (prod_ne_zero_iff.mpr hu) hp

end Shape
end Wheel

end Directions.BandGap.Lift

