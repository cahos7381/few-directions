module

public import Addenda.Counting.Corona28Unique

/-!
# Affine recovery from the directions alone

For two circle realizations with at least five units of slack, a
projective equivalence of the directions can always be implemented
by rotating or reflecting one of the rims. At the first defective
threshold all realizations therefore differ only by a circle isometry
and unrestricted deletions, subject to cardinality.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P Q S D E : Finset ℂ} {h b t n : ℕ} {a g x y z : ℂ}

theorem Congruent.unit (hc : Congruent P Q) (hu : UnitSet P) : UnitSet Q := by
  obtain ⟨u,hu',he|he⟩ := hc
  · rw [←he]
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [norm_mul,hu',hu _ hx,one_mul]
  rw [←he]
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  rw [norm_mul,hu',norm_conj,hu _ hx,one_mul]

theorem Congruent.rotate_target (hc : Congruent P Q) (hz : ‖z‖=1) :
    Congruent P (Q.image (z*·)) := by
  obtain ⟨u,hu,he⟩ := hc
  refine ⟨z*u,by rw [norm_mul,hz,hu,one_mul],?_⟩
  rcases he with he|he
  · left
    rw [←he,image_image]
    exact image_congr fun _ _ => mul_assoc ..
  right
  rw [←he,image_image]
  exact image_congr fun _ _ => mul_assoc ..

theorem Congruent.aligned_points (hc : Congruent P Q) : Aligned P Q := by
  obtain ⟨u,hu,he|he⟩ := hc
  · refine ⟨Symmetry.rotation u,?_⟩
    rw [←he,show ⇑(Symmetry.rotation u) = (u*·) from funext (Symmetry.rotation_apply (unit_ne hu))]
  refine ⟨Symmetry.reflection u,?_⟩
  rw [←he,show ⇑(Symmetry.reflection u) = (fun z => u*conj z)
    from funext (Symmetry.reflection_apply (unit_ne hu))]

theorem Congruent.lift_codes (hc : Congruent (codes Q) (codes P)) :
    ∃ S:Finset ℂ, Congruent Q S ∧ codes P=codes S := by
  obtain ⟨c,hc,h⟩ := hc
  obtain ⟨u,rfl⟩ := root_exists (by decide : 0<2) (unit_ne hc)
  have hu : ‖u‖=1 := (pow_left_inj₀ (norm_nonneg u) zero_le_one (by decide : 2≠0)).mp
    (by rw [←norm_pow,hc,one_pow])
  rcases h with ha|ha
  · refine ⟨Q.image (Symmetry.rotation u),⟨u,hu,.inl ?_⟩,?_⟩
    · exact image_congr fun _ _ => (Symmetry.rotation_apply (unit_ne hu) _).symm
    rw [codes_affine,←ha,codes,image_image]
    apply image_congr
    intro x _
    simp only [Function.comp_apply,Symmetry.rotation_apply (unit_ne hu),←mul_sub,code_mul,code_unit hu]
  refine ⟨Q.image (Symmetry.reflection u),⟨u,hu,.inr ?_⟩,?_⟩
  · exact image_congr fun _ _ => (Symmetry.reflection_apply (unit_ne hu) _).symm
  rw [codes_affine,←ha,codes,image_image]
  apply image_congr
  intro x _
  simp only [Function.comp_apply,Symmetry.reflection_apply (unit_ne hu),←mul_sub,←map_sub,code_mul,
    code_unit hu]
  simp only [code,map_div₀]

theorem equal_aligned (he : codes P=codes Q) : Aligned P Q :=
  ⟨AffineEquiv.refl _ _,lines_eq_iff.mpr (by change codes (P.image id) = _;rw [image_id,he])⟩

theorem aligned_unit (hu : UnitSet P) (hv : UnitSet Q)
    (hm : (codes P).card+5≤2*P.card) (hn : (codes P).card+5≤2*Q.card) :
    Aligned P Q ↔ ∃ S:Finset ℂ, Congruent Q S ∧ codes P=codes S := by
  constructor
  · intro ha
    have hc := ha.card
    rw [card_lines,card_lines] at hc
    obtain ⟨h,hh,hp⟩ := (unit_frame hu (by rwa [card_lines])).2
    obtain ⟨k,hk,hq⟩ := (unit_frame hv (by rw [card_lines,←hc];exact hn)).2
    rw [card_lines] at hp hq
    exact ((aligned_iff (by omega) (by omega) hh.periodic hk.periodic).mp ha).symm.lift_codes
  rintro ⟨S,hs,he⟩
  exact (equal_aligned he).trans hs.aligned_points.symm

theorem Common.secondary_aligned (o : Common P h) (hn : fill (P*P) h≠P*P)
    (he : (4*classes P-3)*P.card=(2*classes P-1)*(P*P).card)
    (hm : (codes P).card+5≤2*P.card) (hu : UnitSet Q)
    (hq : (codes P).card+5≤2*Q.card) :
    Aligned P Q ↔ ∃ S⊆P, Congruent Q S := by
  rw [aligned_unit o.unit hu hm hq]
  constructor
  · rintro ⟨S,hs,he'⟩
    have hh := hs.card
    obtain ⟨_,z,hz,ht⟩ := (o.secondary_codes hn he hm S).mp
      ⟨hs.unit hu,by rw [←he'];omega,he'⟩
    have hz' := roots_unit o.pos hz
    refine ⟨S.image (conj z*·),?_,hs.rotate_target (by rw [norm_conj,hz'])⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (ht hy)
    rwa [←mul_assoc,mul_comm (conj z),unit_conj hz',one_mul]
  rintro ⟨S,hs,hc⟩
  have hh := hc.card
  have hi : S⊆P.image ((1:ℂ)*·) := by simpa
  exact ⟨S,hc,((o.secondary_codes hn he hm S).mpr
    ⟨by omega,1,one_mem_roots o.pos,hi⟩).2.2⟩

theorem Common.secondary_same_size (o : Common P h) (hn : fill (P*P) h≠P*P)
    (he : (4*classes P-3)*P.card=(2*classes P-1)*(P*P).card)
    (hm : (codes P).card+5≤2*P.card) (hu : UnitSet Q) (hq : Q.card=P.card) :
    Aligned P Q ↔ Congruent Q P := by
  rw [o.secondary_aligned hn he hm hu (by rwa [hq])]
  constructor
  · rintro ⟨S,hs,hc⟩
    have hh := hc.card
    rwa [←eq_of_subset_of_card_le hs (by omega)]
  exact fun hc => ⟨_,Subset.rfl,hc⟩

end Directions.Corona
