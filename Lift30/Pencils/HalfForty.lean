/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfTable

/-!
# A uniform bound for non-torsion pairs of layers
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
open LinearBound _root_.Directions.Chord

variable {h D B : ℕ} {p g : ℂ} {A P : Finset ℂ}

namespace Residue

theorem within (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1) (hg : ‖g‖=1) (hf : Free g)
    (ha : TwoLayers A h g) : (A.filter fun x => fan p x∈codes A).card ≤ 36 := by
  have hn := unit_ne hg
  have h₁ : Directions.layer h 1=roots h := by
    ext x
    rw [mem_layer hh one_ne_zero,one_pow,mem_roots hh]
  have hs : A.filter (fun x => fan p x∈codes A) ⊆
      (band h p 1 1 ∪ band h p 1 g ∪ band h p 1 (g^2)) ∪
      (band h p g 1 ∪ band h p g g ∪ band h p g g⁻¹) := by
    intro x hx
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    have hx' := ha.sub hx
    rw [ha.dirs,←neg_roots,←neg_layer,←neg_layer,←image_union,←image_union,
      ←partner_eq ((mem_union.mp hx').elim (roots_unit hh) (layer_unit hh hg)) p] at hf
    have ht : x * partner p x ∈ roots h ∪ Directions.layer h g ∪ Directions.layer h (g^2) :=
      by
        obtain ⟨u,hu,e⟩ := mem_image.mp hf
        exact neg_injective e ▸ hu
    rw [mem_union,mem_union,mem_roots hh,mem_layer hh hn,
      mem_layer hh (pow_ne_zero 2 hn),mul_pow] at ht
    rcases mem_union.mp hx' with hx|hx
    · refine mem_union_left _ ?_
      rw [(mem_roots hh).mp hx,one_mul] at ht
      rw [←h₁] at hx
      rcases ht with (e|e)|e
      · exact mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨hx,by rw [h₁,mem_roots hh];exact e⟩))
      · exact mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨hx,(mem_layer hh hn).mpr e⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨hx,(mem_layer hh (pow_ne_zero 2 hn)).mpr e⟩)
    refine mem_union_right _ ?_
    rw [(mem_layer hh hn).mp hx,←pow_mul,mul_comm 2 h,pow_mul,pow_two] at ht
    rcases ht with (e|e)|e
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,by
        rw [mem_layer hh (inv_ne_zero hn),inv_pow]
        exact mul_left_cancel₀ (pow_ne_zero h hn) (e.trans (mul_inv_cancel₀ (pow_ne_zero h hn)).symm)⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,by
        rw [h₁,mem_roots hh]
        exact mul_left_cancel₀ (pow_ne_zero h hn) (e.trans (mul_one _).symm)⟩))
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,
      (mem_layer hh hn).mpr (mul_left_cancel₀ (pow_ne_zero h hn) e)⟩))
  have b : Row h p 1 g := ⟨hh,hp,ho,norm_one,hg⟩
  have e : Row h p g⁻¹ g := ⟨hh,hp,ho,by rw [norm_inv,hg,inv_one],hg⟩
  have union (X Y Z : Finset ℂ) : (X∪Y∪Z).card ≤ X.card+Y.card+Z.card :=
    (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  have hu := (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add (union ..) (union ..)))
  rw [←b.reverse,←e.reverse] at hu
  have := bound hh hp ho hg hf
  omega

end Residue

theorem Double.non_torsion (s : Double P A 1 h g) (hg : Residue.Free g) :
    3*h+A.card ≤ (codes P).card+36 := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < ((P\A).erase 0).card by
    have := card_image_le (f:=symmetry) (s:=(P\A).erase 0)
    rw [s.count] at this
    omega)
  have hu := s.core.onCurve
  have ho : ‖p‖≠1 := s.core.offCurve _ (mem_erase.mp hp).2
  have hl := Residue.within s.pos (mem_erase.mp hp).1 ho (hu _ s.layer.mem) hg s.layer
  have he := fan_exact ho hu (Subset.refl (codes A))
  have hs : (A.image (fan p) \ codes A) ∪ codes A ⊆ codes P := by
    refine union_subset (sdiff_subset.trans ?_) (codes_mono s.core.sub)
    exact (image_mono _ (Wheel.Shape.cover _ _ p)).trans (s.target_seen hp)
  have hh := card_le_card hs
  rw [card_union_of_disjoint sdiff_disjoint,s.layer.card] at hh
  omega

theorem Double.limit (s : Double P A 1 h g) :
    5*P.card ≤ 2*(codes P).card+87 := by
  by_cases hg : Residue.Free g
  · have ha := s.non_torsion hg
    have hb := s.layer.size s.pos (unit_ne (s.core.onCurve _ s.layer.mem))
    have hc := s.size
    omega
  unfold Residue.Free at hg
  push Not at hg
  obtain ⟨k,hk,he⟩ := hg
  have := s.torsion k hk he
  omega

open Literal

/-- Every two-layer obstruction to a single regular polygon has deficit
at most 87. The stronger bound 43 holds for torsion rotations. -/
theorem five_halves (B : ℕ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, LineBound P B → N ≤ P.card →
      2*(slopes P).card+88 ≤ 5*P.card →
      (∃ (F : PlaneMap) (q : ℂ → Prop), Standard q ∧ ∀ z∈P, F z=0 ∨ q (F z)) ∨
      ∃ (F : PlaneMap) (A : Finset ℂ) (h : ℕ) (p : ℂ),
        Wheel.Shape (P.image F) A h p ∧ h+A.card ≤ (slopes P).card+14 := by
  obtain ⟨N,hN⟩ := bounded_half_layers 1 B le_rfl
  refine ⟨N,?_⟩
  intro P hb hn hm
  rcases hN P hb hn (by omega) with f|⟨F,A,h,s|⟨g,s⟩⟩
  · exact Or.inl f.zero
  · obtain ⟨p,hp⟩ := s.shape
    refine Or.inr ⟨F,A,h,p,hp,?_⟩
    have := s.price
    rw [card_codes_affine,←card_lines,←card_slopes] at this
    omega
  have := s.limit
  rw [card_codes_affine,←card_lines,←card_slopes,card_image_of_injective _ F.injective] at this
  omega

end HalfFan

end Directions.BandGap.Lift

