/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfIdentity

/-!
# The exact price of all antipodal pole classes on one regular layer
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
open _root_.Directions.Chord LinearBound

variable {P A I : Finset ℂ} {p x : ℂ} {D h : ℕ}

theorem chord_iff (hh : 0<h) (hx : x∈roots h) :
    fan p x ∈ Directions.layer h (-1) ↔ x∈Wheel.ends h p := by
  rw [Wheel.ends,mem_filter,and_iff_right hx]
  refine ⟨partner_mem hh hx,?_⟩
  intro hy
  rw [←partner_eq (roots_unit hh hx)]
  exact mem_image.mpr ⟨_,mul_mem_roots hh hx hy,neg_one_mul _⟩

namespace Single

theorem all_of_odd (s : Single P A D h) (hi : I⊆(P\A).erase 0)
    (hn : I.card=D) (ho : ¬Even h) : I=P\A := by
  have := mt s.even ho
  have := card_sdiff_add_card_eq_card s.core.sub
  exact eq_of_subset_of_card_le (hi.trans (erase_subset ..)) (by omega)

theorem centre (s : Single P A D h) (h0 : 0∈P) :
    ∀ x∈A, code x∈codes A := by
  have he : Even h := by
    by_contra ho
    obtain ⟨I,hi,_,hn,_⟩ := s.representatives
    have hu : 0∈I := by
      rw [s.all_of_odd hi hn ho]
      exact mem_sdiff.mpr ⟨h0,fun h => unit_ne (s.core.onCurve _ h) rfl⟩
    exact (mem_erase.mp (hi hu)).1 rfl
  intro x hx
  rw [code_unit (s.core.onCurve _ hx),Trim.old s.pos he s.layer,pow_two]
  exact mul_mem_roots s.pos (s.layer.sub hx) (s.layer.sub hx)

theorem targets_sub (s : Single P A D h) (hi : I⊆(P\A).erase 0)
    (hj : Set.InjOn symmetry ↑I) (hn : I.card=D) (hp : p∈I) :
    targets P A p ⊆ roots h := by
  unfold targets
  split
  · rename_i hm
    refine Trim.double s.pos (Classical.byContradiction ?_) s.layer.sub
    intro ho
    have he : -p∈I := by
      rw [s.all_of_odd hi hn ho]
      refine mem_sdiff.mpr ⟨hm,?_⟩
      intro hh
      have hu := s.core.onCurve _ hh
      rw [norm_neg] at hu
      exact s.core.offCurve _ (mem_erase.mp (hi hp)).2 hu
    exact (mem_erase.mp (hi hp)).1 (neg_eq_self.mp (hj he hp (by simp [symmetry])))
  exact s.layer.sub

theorem identity (s : Single P A D h) (hi : I⊆(P\A).erase 0)
    (hj : Set.InjOn symmetry ↑I) (hn : I.card=D)
    (hc : ∀ x∈(P\A).erase 0, x∈I ∨ -x∈I) :
    (codes P).card + (∑ p∈I, (targets P A p ∩ Wheel.ends h p).card) + excess I (rays P A) =
      h + D*A.card + (twins P I).card * imbalance A + (extra P A I).card := by
  have ht (p) (hp : p∈I) := s.targets_sub hi hj hn hp
  have hz (p) (hp : p∈I) : codes (targets P A p) ⊆ codes A := by
    intro d hd
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hd
    rw [s.layer.dirs,code_chord (s.target_unit _ _ hx) (s.target_unit _ _ hy) hne]
    exact mem_image.mpr ⟨_,mul_mem_roots s.pos (ht _ hp hx) (ht _ hp hy),neg_one_mul _⟩
  have he (p) (hp : p∈I) : targets P A p ∩ Wheel.ends h p = oldVertices P A p := by
    ext x
    rw [oldVertices,mem_filter,mem_inter,s.layer.dirs]
    exact and_congr_right (fun hx => (chord_iff s.pos (ht _ hp hx)).symm)
  rw [sum_congr rfl (fun p hp => congrArg card (he p hp)),
    s.toCircular.identity hi hn hc s.centre hz,s.layer.card s.pos]

theorem three_gap (s : Single P A 2 h) : h+2*A.card ≤ (codes P).card+84 ∧
    3*P.card + h ≤ (codes P).card + 99 + A.card := by
  have := s.price
  have := s.size
  omega

end Single

open Literal

/-- At slope 3, two genuinely distinct exceptional classes force a polygon
with at most 99 missing vertices, and the same number bounds the deficit below 3n. -/
theorem three (B : ℕ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, LineBound P B → N ≤ P.card → (slopes P).card ≤ 3*P.card →
    Fewer P 2 ∨ ∃ (F : PlaneMap) (A : Finset ℂ) (h : ℕ),
      Single (P.image F) A 2 h ∧ 3*P.card + h ≤ (slopes P).card + 99 + A.card := by
  obtain ⟨N,hN⟩ := bounded_half_single 2 B (by decide)
  refine ⟨N+800,?_⟩
  intro P hb hn hm
  rcases hN P hb (by omega) (by omega) with f|⟨F,A,h,s⟩
  · exact Or.inl f
  refine Or.inr ⟨F,A,h,s,?_⟩
  have := s.three_gap.2
  rwa [card_image_of_injective _ F.injective,card_codes_affine,←card_lines,←card_slopes] at this

end HalfFan

end Directions.BandGap.Lift

